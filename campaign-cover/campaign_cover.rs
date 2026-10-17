//! Standalone, dependency-free campaign that enumerates every three-colour
//! DISTANCE-AWARE algorithm which neither of this project's checkers can decide
//! under regular lights.
//!
//! ```text
//! rustc -O -o campaign_cover campaign_cover.rs
//! ```
//!
//! No cargo, no crates.io, no network.  One file, as `campaign-dual/`.
//!
//! # The two checkers, and what each licenses
//!
//! ```text
//! src/bin/fast_check.rs    OVER-approximates the adversary.
//!                          PASS     => the algorithm solves rendezvous.
//!                          silence  => nothing follows.
//!
//! src/bin/lasso_check.rs   UNDER-approximates the adversary.
//!                          LIVELOCK => the algorithm does NOT solve rendezvous,
//!                                      because an explicit infinite execution
//!                                      is exhibited and can be replayed.
//!                          silence  => nothing follows.
//! ```
//!
//! YES is a `fast_check` PASS.  NO is a `lasso_check` LIVELOCK.  UNDECIDED is
//! neither, and it is **never** evidence that an algorithm works: both silences
//! are empty.  Both checkers are transcribed into this file so that the server
//! needs nothing but `rustc`.
//!
//! # The space, and why it is reachable
//!
//! A distance-aware algorithm at three colours is nine APART rules plus nine
//! CO-LOCATED rules, each one of nine `(new colour, move)` pairs:
//!
//! ```text
//! 9^9 x 9^9 = 9^18 = 150 094 635 296 999 121
//! ```
//!
//! which at the measured rate is 673 core-years.  Two things collapse it.
//!
//! **Apart-independence (Lemma L3).**  An execution in which no Look ever finds
//! the other robot at the looker's own position never consults a co-located
//! rule, so it refutes *every* filling of them.  Phase 0 runs the class-L sweep
//! under `--no-colocated` — which only removes adversary choices, so a LIVELOCK
//! stays sound — at three escalating settings:
//!
//! ```text
//! --budgets 20000,400000                          64 580 166 -> 1879
//! the survivors at --budgets 12800000 --skip-dfs --lean-bfs  -> 576
//! those at --flight-keep 0                                   ->  537
//! ```
//!
//! So 64 579 629 canonical apart parts are refuted without a single co-located
//! Look, and every distance-aware algorithm carrying one of them is NO.  What
//! is left is the residue of 537.  Phase 0 re-derives them here and cross-checks
//! the result against `residue-3col-regular.txt`; it does not read that file as
//! input.
//!
//! **Covering (the mechanism this program is named for).**  For one residue
//! apart part there are still 9^9 = 387 420 489 fillings of the co-located
//! rules, and at the measured cost of a checker run on this population that is
//! years per apart part.  But a refutation READS only a few of the nine
//! co-located rules — measured here: one in about three quarters of them, two
//! or three in nearly all the rest.  A refutation that reads the rules at slots
//! `S` is equally an execution of every filling that agrees with it on `S`, so
//! it covers 9^(9-|S|) fillings: 43 046 721 for a single slot.  The sweep
//! therefore enumerates the fillings, skips the ones a collected pattern
//! already covers, and runs the checker only on the rest.
//!
//! # The soundness obligation that is new here
//!
//! A covered filling is reported NO on the strength of a refutation found for a
//! DIFFERENT filling.  That is sound only if the execution really consults no
//! co-located rule outside the pattern, so the extraction must be exact:
//! `replay_cert` replays the lasso in exact rationals and sets a bit for a slot
//! whenever a Look observes the other robot at the looker's own position
//! (`p == me.pos`).  If extraction under-reported one slot, this program would
//! emit false NOs over tens of millions of algorithms in silence.
//!
//! It is therefore a control and not an assumption, in four places:
//!
//! ```text
//! * replay_cert re-derives every observation from the event list alone and the
//!   result is compared, rational for rational, with what `witness` recorded;
//!   a certificate whose replay disagrees is discarded rather than used.
//! * --cover-audit M  takes M covered fillings per apart part, builds the ACTUAL
//!   algorithm, replays the borrowed certificate against it, and requires the
//!   observations, the co-located slot set, the phases and gather-freeness to
//!   come out identical.  A failure aborts the shard.
//! * the certificates it produces are written out, so
//!   `scripts/check_certificate_n.py` -- which shares no code with any of this
//!   -- replays them against the covered algorithm's own code string.
//! * --selftest mutates a pattern-covered filling at a slot OUTSIDE the pattern
//!   and requires the checker to still refute it, and mutates one INSIDE the
//!   pattern and requires the borrowed certificate to stop replaying.
//! ```
//!
//! # What the sweep can and cannot conclude
//!
//! Only the NO side is covered.  A YES or an UNDECIDED is a statement about one
//! filling and is never generalised: those fillings are each run through both
//! checkers individually, and each one is written out.  In particular an
//! UNDECIDED filling that a later pattern turns out to cover is re-classified NO
//! at the end of its apart part (`settle`), and a YES that any pattern covers is
//! a contradiction between the two checkers and aborts the run.
//!
//! # The four ways a filling can fail to be decided
//!
//! `campaign/RESULTS.md` §2.5 records a defect in the earlier work in which a
//! cap silently dropped successors while the output still called the space
//! exhausted.  So "the checkers looked and found nothing" is kept apart from
//! "the checker was cut off", in every progress line, in the summary, and on
//! every line of the undecided file:
//!
//! ```text
//! exh    the reachable quotient graph was built in full against the FULL
//!        adversary and every strongly connected component tested, and
//!        fast_check did not certify it.  No larger budget changes this.
//! rexh   the same, but against a RESTRICTED adversary (--flight-keep), whose
//!        graph is a subgraph: this is NOT budget-independence.
//! trunc  the state budget ran out.  The search saw a strict subgraph.
//! cap    COORD_CAP dropped a successor.  A strict subgraph, and no budget
//!        closes it.
//! ```
//!
//! Only `exh` means the checker looked.  `trunc` and `cap` are budget, not
//! evidence, and they are summed and printed separately everywhere.
//!
//! # Provenance
//!
//! The exact continuous model, the staged pipeline, the affine normalisation,
//! the lasso search, the certificate writer and the whole of `selftest_model`
//! are transcribed unchanged from `campaign-dual/campaign_dual.rs`, which took
//! them from `src/bin/lasso_check.rs`.  The over-approximating checker in
//! `mod over` is transcribed from `src/bin/fast_check.rs` (its `Checker`,
//! `check_fsync`, `check_ssync`, `end_move`, `has_bad_scc`).  The covering
//! mechanism is new, and `scripts/cover_prototype.py` and
//! `scripts/cover_close.py` are its feasibility probes.
//!
//! Run `./campaign_cover selftest` before launching anything; `run.sh` gates on
//! it.  See README.md.

use std::collections::HashMap;
use std::fs;
use std::hash::{BuildHasherDefault, Hasher};
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

// ------------------------------------------------------------------ algebra

const M_STAY: u32 = 0;
const M_HALF: u32 = 1;
const M_OTHER: u32 = 2;

/// Largest palette supported.  `Algo`'s tables hold `2 * MAXCOLORS^2` entries.
const MAXCOLORS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Light {
    Atomic,
    Regular,
    Safe,
}

/// Which clauses of the cyclic phase rule are assumed.  Transcribed from
/// `campaign/campaign.rs`; `Free` is clauses 1-3 and is the level this campaign
/// runs, because clauses 1-3 are what the three-colour census establishes
/// exhaustively.  The others are kept only so that `--selftest decoder` can
/// compare every level against `campaign/campaign.rs`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[allow(dead_code)]
enum Level {
    /// clauses 1-3: every other rule keeps its color but may move freely
    Free,
    /// clauses 1-4: predecessor rules may move, and each opposite pair has
    /// exactly one ToOther and one Stay
    Opp,
    /// only predecessor rules may move; the rest is Stay
    Sub,
    /// nothing outside agreement and successor rules acts at all
    Strict,
}

/// A full-lights algorithm as a flat table, indexed exactly as in
/// `fast_check::Algo` and `lasso_check::Algo`, so that code strings are
/// interchangeable between all three binaries.
///
/// `class_l` algorithms have one table, consulted whatever the relative
/// position; distance-aware ones have two, the `same_position` table first.
/// The cyclic phase rule lives entirely in the class-L half: it is a rule about
/// (my colour, other colour) and nothing else.
#[derive(Clone, Copy)]
struct Algo {
    n: u32,
    class_l: bool,
    nc: [u8; 2 * MAXCOLORS * MAXCOLORS],
    mv: [u8; 2 * MAXCOLORS * MAXCOLORS],
}

impl Algo {
    fn new(n: u32, class_l: bool) -> Self {
        Algo { n, class_l, nc: [0; 2 * MAXCOLORS * MAXCOLORS], mv: [0; 2 * MAXCOLORS * MAXCOLORS] }
    }

    fn nrules(n: u32, class_l: bool) -> usize {
        let base = (n * n) as usize;
        if class_l {
            base
        } else {
            2 * base
        }
    }

    #[inline(always)]
    fn idx(&self, same_position: bool, me: u32, other: u32) -> usize {
        let base = (self.n * self.n) as usize;
        let off = (me * self.n + other) as usize;
        if self.class_l || same_position {
            off
        } else {
            base + off
        }
    }

    #[inline(always)]
    fn get(&self, same_position: bool, me: u32, other: u32) -> (u32, u32) {
        let i = self.idx(same_position, me, other);
        (self.nc[i] as u32, self.mv[i] as u32)
    }

    /// The `i`-th algorithm of the unrestricted class-`class_l` space, digits
    /// being the mixed-radix expansion in base `3n`.  Used only by `--selftest`,
    /// which has to enumerate the two-colour distance-aware space and the
    /// three-colour class-L space; the campaign proper enumerates the cyclic
    /// phase rule with `pattern` below.
    fn from_digits(n: u32, class_l: bool, digits: &[u32]) -> Self {
        let mut a = Algo::new(n, class_l);
        for (i, d) in digits.iter().enumerate() {
            a.nc[i] = (d % n) as u8;
            a.mv[i] = (d / n) as u8;
        }
        a
    }

    /// The project's code string, byte-identical to what
    /// `synth_lights::Algorithm::as_code` prints for the same table: guards in
    /// `me`-major order, the `same_position` table first with an `s` suffix and
    /// the apart one with a `d` suffix (class L has neither suffix nor a second
    /// table), then `__`, then one `<move><colour>` action per guard.
    fn code(&self) -> String {
        let mvc = ["S", "H", "O"];
        let mut g = Vec::new();
        let mut a = Vec::new();
        let sps: &[bool] = if self.class_l { &[true] } else { &[true, false] };
        for &sp in sps {
            for me in 0..self.n {
                for ot in 0..self.n {
                    g.push(if self.class_l {
                        format!("{me}{ot}")
                    } else if sp {
                        format!("{me}{ot}s")
                    } else {
                        format!("{me}{ot}d")
                    });
                    let i = self.idx(sp, me, ot);
                    a.push(format!("{}{}", mvc[self.mv[i] as usize], self.nc[i]));
                }
            }
        }
        format!("{}__{}", g.join("_"), a.join("_"))
    }

    fn parse(n: u32, class_l: bool, code: &str) -> Result<Algo, String> {
        let (gs, acts) = code.split_once("__").ok_or("missing '__' separator")?;
        let gs: Vec<&str> = gs.split('_').collect();
        let acts: Vec<&str> = acts.split('_').collect();
        if gs.len() != acts.len() {
            return Err(format!("{} guards but {} actions", gs.len(), acts.len()));
        }
        let expected = Algo::nrules(n, class_l);
        if gs.len() != expected {
            return Err(format!("{} guards, model expects {expected}", gs.len()));
        }
        let mut a = Algo::new(n, class_l);
        for (g, act) in gs.iter().zip(acts.iter()) {
            let gb = g.as_bytes();
            if gb.len() != if class_l { 2 } else { 3 } {
                return Err(format!("malformed guard \"{g}\""));
            }
            let me = (gb[0] as char).to_digit(10).ok_or("bad guard colour")?;
            let ot = (gb[1] as char).to_digit(10).ok_or("bad guard colour")?;
            if me >= n || ot >= n {
                return Err(format!("guard colour out of range in \"{g}\""));
            }
            let sp = class_l || gb[2] == b's';
            if !class_l && gb[2] != b's' && gb[2] != b'd' {
                return Err(format!("malformed guard \"{g}\""));
            }
            let ab = act.as_bytes();
            if ab.len() != 2 {
                return Err(format!("malformed action \"{act}\""));
            }
            let mv = match ab[0] {
                b'S' => M_STAY,
                b'H' => M_HALF,
                b'O' => M_OTHER,
                _ => return Err(format!("bad move in action \"{act}\"")),
            };
            let nc = (ab[1] as char).to_digit(10).ok_or("bad action colour")?;
            if nc >= n {
                return Err(format!("action colour out of range in \"{act}\""));
            }
            let i = a.idx(sp, me, ot);
            a.nc[i] = nc as u8;
            a.mv[i] = mv as u8;
        }
        Ok(a)
    }

    /// Lexicographically smallest of its colour-permutation class?  Identical to
    /// `fast_check`'s and `lasso_check`'s test, so the three enumerate the same
    /// representatives.
    fn is_canonical(&self, perms: &[Vec<u32>], inv: &[Vec<u32>]) -> bool {
        let n = self.n;
        let nr = Algo::nrules(n, self.class_l);
        let base = (n * n) as usize;
        for (p, pinv) in perms.iter().zip(inv.iter()).skip(1) {
            for i in 0..nr {
                let sp = self.class_l || i < base;
                let off = i % base;
                let (me, ot) = ((off / n as usize) as u32, (off % n as usize) as u32);
                let (snc, smv) = self.get(sp, me, ot);
                let (onc, omv) = self.get(sp, pinv[me as usize], pinv[ot as usize]);
                let sv = smv * n + snc;
                let pv = omv * n + p[onc as usize];
                if pv < sv {
                    return false;
                }
                if pv > sv {
                    break;
                }
            }
        }
        true
    }

    // ------------------------------------------------- the cyclic phase rule
    //
    // Transcribed from `campaign/campaign.rs`, which ran the over-approximating
    // campaign over exactly this enumeration.  `--selftest decoder` streams both
    // decoders' tables and compares them byte for byte over the whole space at
    // three and four colours, at every level, so "same algorithms in the same
    // order" is checked rather than asserted.

    /// unordered pairs of colors adjacent in neither direction of the cycle
    fn opposite_pairs(n: u32) -> Vec<(u32, u32)> {
        let mut v = Vec::new();
        for c in 0..n {
            for o in (c + 1)..n {
                if o != (c + 1) % n && o != (c + n - 1) % n {
                    v.push((c, o));
                }
            }
        }
        v
    }

    fn free_moves(n: u32, level: Level) -> u32 {
        match level {
            // saturating: at n = 1 the subtraction would wrap a u32 and the
            // resulting exponent would make `pattern_count` nonsense.  A
            // one-colour palette is refused in `parse_args`, so this is belt
            // and braces -- but an overflow that is only caught downstream by
            // another guard is exactly the kind of thing that stops being
            // caught when the downstream guard moves.
            Level::Free => (n * n).saturating_sub(2 * n),
            Level::Sub | Level::Opp => {
                if n >= 3 {
                    n
                } else {
                    0
                }
            }
            Level::Strict => 0,
        }
    }

    /// Size of the space, in `u128` because it overflows `u64` from seven
    /// colours on.  `campaign/RESULTS.md` §2.5(4) records the earlier program
    /// wrapping here and enumerating a truncated index range while still
    /// advertising `--colors ... max 8`; `parse_args` rejects any palette whose
    /// space does not fit in the `u64` index instead.
    fn pattern_count(n: u32, level: Level) -> u128 {
        (3 * n as u128).pow(n)
            * 3u128.pow(Self::free_moves(n, level))
            * 2u128.pow(if level == Level::Opp {
                Self::opposite_pairs(n).len() as u32
            } else {
                0
            })
    }

    /// The `idx`-th algorithm of the cyclic phase rule, at the given level.
    /// The cycle is fixed to 0 -> 1 -> ... -> n-1 -> 0 and the meeting color to
    /// 0, which uses up exactly the color-permutation symmetry.
    fn pattern(n: u32, level: Level, idx: u64) -> Algo {
        let mut a = Algo::new(n, true);
        let mut v = idx;
        for c in 0..n {
            let i = a.idx(true, c, c);
            a.nc[i] = ((c + 1) % n) as u8;
            a.mv[i] = if c == 0 { M_HALF as u8 } else { M_STAY as u8 };
            let d = (v % (3 * n as u64)) as u32;
            v /= 3 * n as u64;
            let j = a.idx(true, c, (c + 1) % n);
            a.nc[j] = (d % n) as u8;
            a.mv[j] = (d / n) as u8;
        }
        for c in 0..n {
            for o in 0..n {
                if o == c || o == (c + 1) % n {
                    continue;
                }
                let is_pred = o == (c + n - 1) % n;
                let free = match level {
                    Level::Free => true,
                    Level::Sub | Level::Opp => is_pred,
                    Level::Strict => false,
                };
                let k = a.idx(true, c, o);
                a.nc[k] = c as u8;
                a.mv[k] = if free {
                    let m = (v % 3) as u8;
                    v /= 3;
                    m
                } else {
                    M_STAY as u8
                };
            }
        }
        if level == Level::Opp {
            for (c, o) in Self::opposite_pairs(n) {
                let (from, to) = if v % 2 == 0 { (c, o) } else { (o, c) };
                v /= 2;
                a.mv[a.idx(true, from, to)] = M_OTHER as u8;
                a.mv[a.idx(true, to, from)] = M_STAY as u8;
            }
        }
        a
    }
}

fn permutations(n: u32) -> (Vec<Vec<u32>>, Vec<Vec<u32>>) {
    fn rec(cur: &mut Vec<u32>, k: usize, out: &mut Vec<Vec<u32>>) {
        if k == cur.len() {
            out.push(cur.clone());
            return;
        }
        for i in k..cur.len() {
            cur.swap(k, i);
            rec(cur, k + 1, out);
            cur.swap(k, i);
        }
    }
    let mut perms = Vec::new();
    rec(&mut (0..n).collect(), 0, &mut perms);
    perms.sort();
    let inv = perms
        .iter()
        .map(|p| {
            let mut q = vec![0u32; n as usize];
            for (k, &v) in p.iter().enumerate() {
                q[v as usize] = k as u32;
            }
            q
        })
        .collect();
    (perms, inv)
}

// ------------------------------------------------- stage 1: exact FSYNC
//
// A fully synchronous round is the legal asynchronous event sequence
//
//     a.Look b.Look a.BW a.EW b.BW b.EW a.BM b.BM a.EM b.EM
//
// (or the same with the two EndMoves swapped).  Both Looks precede both
// BeginWrites, so no Look is inside a write window and no Look catches a robot
// in flight: the observations are truthful and unique, whatever the light
// consistency.
//
// At a round boundary both robots are idle with no pending move, so equal
// positions would *be* a rendezvous; hence every round starts with the robots
// apart and the co-located rules are never consulted.  Put the robots at 0 and
// 1: dest_a in {0, 1/2, 1} and dest_b in {1, 1/2, 0} according to the move, and
//
//   * the round ends gathered iff dest_a == dest_b, i.e. iff the move pair is
//     (Stay,ToOther), (ToHalf,ToHalf) or (ToOther,Stay);
//   * otherwise neither landing order passes through a gathered configuration
//     (an intermediate gathering needs the still-standing robot's pending move
//     to be Stay and the other to land on it, which is one of those three
//     pairs);
//   * the surviving pair of positions is again two distinct points, so up to an
//     affine map (Lemma L1, with alpha < 0 allowed) the configuration is again
//     0 and 1.
//
// So the exact FSYNC dynamics is the deterministic map on colour pairs below,
// and a colour pair that never gathers is a genuine livelock: every round gives
// each robot a full cycle, and returning to the same colour pair returns the
// configuration to an affine image of itself.

/// `true` when some initial colour pair never gathers under FSYNC.
fn fsync_livelock(a: &Algo) -> bool {
    let n = a.n;
    // deterministic map, so a start livelocks iff it has not gathered after n^2
    // rounds (the colour pair must repeat by then)
    for ca0 in 0..n {
        for cb0 in 0..n {
            let (mut ca, mut cb) = (ca0, cb0);
            let mut gathered = false;
            for _ in 0..(n * n + 1) {
                let (nca, mva) = a.get(false, ca, cb);
                let (ncb, mvb) = a.get(false, cb, ca);
                if (mva == M_STAY && mvb == M_OTHER)
                    || (mva == M_HALF && mvb == M_HALF)
                    || (mva == M_OTHER && mvb == M_STAY)
                {
                    gathered = true;
                    break;
                }
                ca = nca;
                cb = ncb;
            }
            if !gathered {
                return true;
            }
        }
    }
    false
}

// ------------------------------------------------- stage 2: exact SSYNC
//
// Same argument.  A round activates robot a alone, robot b alone, or both.  A
// single-robot round is the event sequence a.Look a.BW a.EW a.BM a.EM with b
// idle throughout, so again nothing is read ambiguously and the co-located
// rules are never consulted.  With the robots at 0 and 1, a alone reaches
// {0, 1/2} — gathered exactly when its move is ToOther — and the pair of
// positions is again two distinct points, i.e. 0 and 1 up to an affine map.
// A livelock now needs a fair cycle: an SCC of the n^2-state colour graph
// containing an activation of each robot.

/// `true` when the SSYNC graph has a gather-free SCC activating both robots.
fn ssync_livelock(a: &Algo) -> bool {
    let ns = (a.n * a.n) as usize;
    let succ = ssync_edges(a);
    has_fair_scc(ns, |s| succ[s])
}

/// The SSYNC colour graph: for each colour pair, the round in which only `a`
/// acts, only `b` acts, or both do.  A slot with label 0 is a round that
/// gathers, so it carries no edge.
///
/// Extracted so that `selftest_ssync` can check these edges against a
/// simulation with exact positions rather than against a copy of the rules
/// below.  Three things are asserted there and all three are assumed here:
/// that a lone mover gathers exactly when its move is ToOther, that both
/// movers gather exactly on the three pairs listed, and that the two robots
/// remain at distinct points otherwise -- which is what lets a colour pair
/// stand for a configuration.
fn ssync_edges(a: &Algo) -> Vec<[(usize, u8); 3]> {
    let n = a.n as usize;
    let ns = n * n;
    // successors, labelled 1 = a acted, 2 = b acted, 3 = both
    let mut succ: Vec<[(usize, u8); 3]> = vec![[(usize::MAX, 0); 3]; ns];
    for ca in 0..n {
        for cb in 0..n {
            let s = ca * n + cb;
            let (nca, mva) = a.get(false, ca as u32, cb as u32);
            let (ncb, mvb) = a.get(false, cb as u32, ca as u32);
            // both activated
            let both_gathers = (mva == M_STAY && mvb == M_OTHER)
                || (mva == M_HALF && mvb == M_HALF)
                || (mva == M_OTHER && mvb == M_STAY);
            if !both_gathers {
                succ[s][0] = ((nca as usize) * n + ncb as usize, 3);
            }
            // a alone: gathers iff a jumps onto b
            if mva != M_OTHER {
                succ[s][1] = ((nca as usize) * n + cb, 1);
            }
            // b alone
            if mvb != M_OTHER {
                succ[s][2] = (ca * n + ncb as usize, 2);
            }
        }
    }
    succ
}

/// Tarjan over a tiny graph; `true` if some SCC carries an internal edge
/// labelled `1` (or `3`) and one labelled `2` (or `3`).
fn has_fair_scc<F: Fn(usize) -> [(usize, u8); 3]>(ns: usize, succ: F) -> bool {
    let mut index = vec![usize::MAX; ns];
    let mut low = vec![0usize; ns];
    let mut onstk = vec![false; ns];
    let mut comp = vec![usize::MAX; ns];
    let mut stack: Vec<usize> = Vec::new();
    let (mut next, mut ncomp) = (0usize, 0usize);
    for s0 in 0..ns {
        if index[s0] != usize::MAX {
            continue;
        }
        let mut frames = vec![(s0, 0usize)];
        index[s0] = next;
        low[s0] = next;
        next += 1;
        stack.push(s0);
        onstk[s0] = true;
        while let Some(&mut (v, ref mut i)) = frames.last_mut() {
            if *i < 3 {
                let (w, lab) = succ(v)[*i];
                *i += 1;
                if lab == 0 {
                    continue;
                }
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    onstk[w] = true;
                    frames.push((w, 0));
                } else if onstk[w] && index[w] < low[v] {
                    low[v] = index[w];
                }
            } else {
                frames.pop();
                if let Some(&(pv, _)) = frames.last() {
                    if low[v] < low[pv] {
                        low[pv] = low[v];
                    }
                }
                if low[v] == index[v] {
                    let id = ncomp;
                    ncomp += 1;
                    let mut members = Vec::new();
                    loop {
                        let w = stack.pop().unwrap();
                        onstk[w] = false;
                        comp[w] = id;
                        members.push(w);
                        if w == v {
                            break;
                        }
                    }
                    let (mut ea, mut eb) = (false, false);
                    for &m in &members {
                        for (w, lab) in succ(m) {
                            if lab != 0 && comp[w] == id {
                                ea |= lab & 1 != 0;
                                eb |= lab & 2 != 0;
                            }
                        }
                    }
                    if ea && eb {
                        return true;
                    }
                }
            }
        }
    }
    false
}

// ---------------------------------------------- stage 3: the exact ASYNC model

const PH_LOOK: u8 = 0;
const PH_BW: u8 = 1;
const PH_EW: u8 = 2;
const PH_BM: u8 = 3;
const PH_EM: u8 = 4;

/// The seven sampled fractions of a flight segment, as twelfths:
/// 0, 1/4, 1/3, 1/2, 2/3, 3/4, 1 — exactly `FLIGHT_SAMPLES` of
/// `proof/flight_model.py`.
const SAMPLES: [i64; 7] = [0, 3, 4, 6, 8, 9, 12];

/// All seven of them.  A `flight_mask` equal to this is the full model; any
/// other value is a weakened adversary, which keeps a LIVELOCK sound but means
/// that exhausting the graph says nothing about the full model.
const FULL_FLIGHT_MASK: u8 = 0x7f;

/// Coordinates are kept normalised (minimum 0, gcd 1).  A successor whose
/// normalised maximum exceeds this is dropped: dropping transitions only weakens
/// the adversary, so it cannot turn an UNKNOWN into a NO.
const COORD_CAP: i64 = 1 << 50;

/// A configuration modulo the affine group: the discrete part, plus the six
/// coordinates `pos, dest, land` of the two robots, translated so the minimum
/// is 0 and divided by their gcd (so the implicit denominator is the maximum).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct St {
    /// `((col*5 + phase)*8 + ncol)` per robot, robot 1 shifted by 9 bits
    d: u32,
    v: [i64; 6],
}

#[inline(always)]
fn pack(col: u32, ph: u8, ncol: u32) -> u32 {
    (col * 5 + ph as u32) * 8 + ncol
}
#[inline(always)]
fn un_col(d: u32) -> u32 {
    d / 40
}
#[inline(always)]
fn un_ph(d: u32) -> u8 {
    ((d / 8) % 5) as u8
}
#[inline(always)]
fn un_ncol(d: u32) -> u32 {
    d % 8
}

impl St {
    #[inline(always)]
    fn part(&self, i: usize) -> u32 {
        if i == 0 {
            self.d & 0x1ff
        } else {
            self.d >> 9
        }
    }
    #[inline(always)]
    fn col(&self, i: usize) -> u32 {
        un_col(self.part(i))
    }
    #[inline(always)]
    fn ph(&self, i: usize) -> u8 {
        un_ph(self.part(i))
    }
    #[inline(always)]
    fn ncol(&self, i: usize) -> u32 {
        un_ncol(self.part(i))
    }
    #[inline(always)]
    fn set(&mut self, i: usize, col: u32, ph: u8, ncol: u32) {
        let p = pack(col, ph, ncol);
        if i == 0 {
            self.d = (self.d & !0x1ff) | p;
        } else {
            self.d = (self.d & 0x1ff) | (p << 9);
        }
    }
    #[inline(always)]
    fn pos(&self, i: usize) -> i64 {
        self.v[3 * i]
    }
    #[inline(always)]
    fn dest(&self, i: usize) -> i64 {
        self.v[3 * i + 1]
    }
    #[inline(always)]
    fn land(&self, i: usize) -> i64 {
        self.v[3 * i + 2]
    }

    /// Definition of `gathered`: both at the same point, and neither owes a move
    /// to anywhere else.  Deliberately generous to the algorithm.
    #[inline(always)]
    fn gathered(&self) -> bool {
        if self.pos(0) != self.pos(1) {
            return false;
        }
        let p = self.pos(0);
        for i in 0..2 {
            match self.ph(i) {
                PH_LOOK => {}
                PH_EM => {
                    if self.land(i) != p {
                        return false;
                    }
                }
                _ => {
                    if self.dest(i) != p {
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[inline]
fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Translate to minimum 0 and divide by the gcd.  Returns `false` (and leaves
/// the state unusable) when the result would exceed `COORD_CAP`.
#[inline]
fn normalise(v: &mut [i64; 6]) -> bool {
    let lo = *v.iter().min().unwrap();
    let mut g = 0i64;
    for x in v.iter_mut() {
        *x -= lo;
        g = gcd(g, *x);
    }
    if g > 1 {
        for x in v.iter_mut() {
            *x /= g;
        }
    }
    *v.iter().max().unwrap() <= COORD_CAP
}

/// One outgoing edge: the successor, the robot that acted, whether the event was
/// an EndMove, and (for witness replay) which reading the Look used.
#[derive(Clone, Copy)]
struct Edge {
    to: St,
    robot: u8,
    is_em: bool,
    /// for a Look: the observed colour; otherwise 0
    seen_col: u8,
    /// for a Look: the index into `SAMPLES`; otherwise 0
    sample: u8,
}

struct Model {
    /// set when `succs` discarded a successor because `normalise` overflowed
    /// `COORD_CAP`; read (and reset) by `run` / `run_bfs` / `witness`.
    capped: std::cell::Cell<bool>,
    n: u32,
    light: Light,
    no_colocated: bool,
    /// which entries of `SAMPLES` a Look may use, as a bit mask.  Bit 0 (the
    /// fraction 0) is always set: it is also the reading used when the other
    /// robot is not in flight.  Clearing a bit removes adversary choices, so a
    /// LIVELOCK found under a mask is a LIVELOCK of the full model -- the
    /// mask costs completeness only.  It exists because a coarser sampling
    /// makes the quotient graph much smaller, so a given state budget reaches
    /// much deeper into it.
    flight_mask: u8,
    /// when false, the O(1) back-edge test is disabled and only Tarjan's
    /// fair-SCC test fires: this is the "materialise the component first"
    /// behaviour, kept so the two strategies can be timed against each other
    early_exit: bool,
}

impl Model {
    /// All legal successors reached by advancing robot `i` by one event.
    /// The colours a Look may read off robot `o`, written into `out`; returns
    /// how many.
    ///
    /// This is the ONLY place the light consistency is interpreted, so that
    /// `selftest_lights` exercises the code the search actually runs rather
    /// than a copy of it.
    ///
    /// The window opens only while `o` sits between its BeginWrite and its
    /// EndWrite AND the colour it is about to publish differs from the one it
    /// shows.  That is Definition 7 of [DHTW23] read narrowly: the reference
    /// Promela model opens the window whenever `o` is computing, even when it
    /// is about to rewrite the colour it already displays.  Reading it narrowly
    /// gives the adversary strictly less, so a LIVELOCK found here is also a
    /// LIVELOCK against the wider adversary -- which is the direction an
    /// under-approximation needs.  It would NOT be sound the other way round.
    fn seen_colours(&self, s: &St, o: usize, out: &mut [u32]) -> usize {
        let in_window = s.ph(o) == PH_EW && s.ncol(o) != s.col(o);
        if !in_window {
            out[0] = s.col(o);
            return 1;
        }
        match self.light {
            Light::Atomic => {
                out[0] = s.col(o);
                1
            }
            Light::Regular => {
                out[0] = s.col(o);
                out[1] = s.ncol(o);
                2
            }
            Light::Safe => {
                for c in 0..self.n {
                    out[c as usize] = c;
                }
                self.n as usize
            }
        }
    }

    /// Twelve times the position a Look may find robot `o` at, for sample index
    /// `si`; `None` when that sample is not on offer.
    ///
    /// The companion of `seen_colours`, and the only place the observed
    /// position is chosen. It is sound only because every value it can return
    /// is a point of the segment `o` is really traversing: `SAMPLES[si]` lies
    /// in `0..=12`, and outside the flight the only sample offered is index 0,
    /// which is `o`'s own position. A build that offered a point off that
    /// segment, or offered any sample but 0 while `o` is not between its
    /// BeginMove and its EndMove -- where `land` still holds the previous
    /// cycle's value -- would be reading a position `o` never occupies, and its
    /// refutations would be worthless. `selftest_flight` checks exactly that.
    fn observed_pos12(&self, s: &St, o: usize, si: usize) -> Option<i64> {
        let in_flight = s.ph(o) == PH_EM && s.land(o) != s.pos(o);
        let nsamp = if in_flight { SAMPLES.len() } else { 1 };
        if si >= nsamp || self.flight_mask & (1 << si) == 0 {
            return None;
        }
        let k = SAMPLES[si];
        Some((12 - k) * s.pos(o) + k * s.land(o))
    }

    /// Successors that are gathered are dropped, as in `proof/l3_check.py`.
    fn succs(&self, a: &Algo, s: &St, i: usize, out: &mut Vec<Edge>) {
        let o = 1 - i;
        match s.ph(i) {
            PH_LOOK => {
                // colours a Look may read off the other robot
                let mut seen = [0u32; MAXCOLORS];
                let nseen: usize = self.seen_colours(s, o, &mut seen);
                // positions a Look may find the other robot at
                let mycol = s.col(i);
                for si in 0..SAMPLES.len() {
                    // twelve times the observed position
                    let q = match self.observed_pos12(s, o, si) {
                        Some(q) => q,
                        None => continue,
                    };
                    let same = 12 * s.pos(i) == q;
                    if same && self.no_colocated {
                        continue;
                    }
                    for &c in seen.iter().take(nseen) {
                        let (nc, mv) = a.get(same, mycol, c);
                        let mut t = *s;
                        // work in the frame scaled by 24, then renormalise
                        for x in t.v.iter_mut() {
                            *x *= 24;
                        }
                        t.v[3 * i + 1] = match mv {
                            M_STAY => 24 * s.pos(i),
                            M_HALF => 12 * s.pos(i) + q,
                            _ => 2 * q,
                        };
                        t.set(i, mycol, PH_BW, nc);
                        if !normalise(&mut t.v) {
                            self.capped.set(true);
                            continue;
                        }
                        if t.gathered() {
                            continue;
                        }
                        out.push(Edge {
                            to: t,
                            robot: i as u8,
                            is_em: false,
                            seen_col: c as u8,
                            sample: si as u8,
                        });
                    }
                }
            }
            PH_BW => {
                let mut t = *s;
                t.set(i, s.col(i), PH_EW, s.ncol(i));
                if !t.gathered() {
                    out.push(Edge { to: t, robot: i as u8, is_em: false, seen_col: 0, sample: 0 });
                }
            }
            PH_EW => {
                let mut t = *s;
                t.set(i, s.ncol(i), PH_BM, s.ncol(i));
                if !t.gathered() {
                    out.push(Edge { to: t, robot: i as u8, is_em: false, seen_col: 0, sample: 0 });
                }
            }
            PH_BM => {
                // rigid motion: the commanded move completes
                let mut t = *s;
                t.v[3 * i + 2] = s.dest(i);
                t.set(i, s.col(i), PH_EM, s.ncol(i));
                if !normalise(&mut t.v) {
                    self.capped.set(true);
                } else if !t.gathered() {
                    out.push(Edge { to: t, robot: i as u8, is_em: false, seen_col: 0, sample: 0 });
                }
            }
            _ => {
                let mut t = *s;
                t.v[3 * i] = s.land(i);
                t.v[3 * i + 1] = s.land(i);
                t.set(i, s.col(i), PH_LOOK, s.ncol(i));
                if !normalise(&mut t.v) {
                    self.capped.set(true);
                } else if !t.gathered() {
                    out.push(Edge { to: t, robot: i as u8, is_em: true, seen_col: 0, sample: 0 });
                }
            }
        }
    }

    fn all_succs(&self, a: &Algo, s: &St, out: &mut Vec<Edge>) {
        out.clear();
        self.succs(a, s, 0, out);
        self.succs(a, s, 1, out);
    }

    /// The initial configurations: both robots idle at 0 and 1, every colouring.
    fn inits(&self) -> Vec<St> {
        let mut v = Vec::new();
        for ca in 0..self.n {
            for cb in 0..self.n {
                let mut s = St { d: 0, v: [0, 0, 0, 1, 1, 1] };
                s.set(0, ca, PH_LOOK, ca);
                s.set(1, cb, PH_LOOK, cb);
                v.push(s);
            }
        }
        v
    }
}

// ------------------------------------------------------------ the lasso search

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    /// a fair gather-free cycle was exhibited: the algorithm provably fails
    Livelock,
    /// nothing was proved
    Unknown,
}

#[derive(Default, Clone, Copy)]
struct Stats {
    states: u64,
    truncated: bool,
    /// a successor was discarded because its normalised maximum exceeded
    /// `COORD_CAP`.  Like `truncated` this means the explored graph is a strict
    /// subgraph of the reachable one, so "no fair SCC here" does not mean "no
    /// fair SCC".  Dropping edges only weakens the adversary, so a LIVELOCK is
    /// unaffected; what it invalidates is the claim that the search was
    /// exhaustive.
    capped: bool,
    /// how the livelock was found: 1 = back edge on the DFS path, 2 = fair SCC
    how: u8,
}

#[derive(Default)]
struct FxHasher(u64);
impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ b as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }
    #[inline]
    fn write_u32(&mut self, x: u32) {
        self.0 = (self.0.rotate_left(5) ^ x as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn write_i64(&mut self, x: i64) {
        self.0 = (self.0.rotate_left(5) ^ x as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}
type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// Re-usable working memory, so that a sweep allocates once per thread.
struct Search {
    m: Model,
    idx: FxMap<St, u32>,
    // Tarjan
    index: Vec<u32>,
    low: Vec<u32>,
    onstk: Vec<bool>,
    comp: Vec<u32>,
    tstack: Vec<u32>,
    // DFS path, for the early back-edge test
    path_depth: Vec<u32>,
    cem: Vec<[u32; 2]>,
    // frames: (state id, next successor, base into `edges`, count)
    fr: Vec<(u32, u32, u32, u32)>,
    edges: Vec<Edge>,
    buf: Vec<Edge>,
    states: Vec<St>,
    /// for the breadth-first pass: the successor range of each state in `edges`
    adj: Vec<(u32, u32)>,
    /// for the breadth-first pass: the interned index of each edge's target,
    /// parallel to `edges`
    to_idx: Vec<u32>,
    /// for the breadth-first pass in `--lean-bfs` mode: `is_em << 1 | robot`,
    /// parallel to `to_idx`.  The fair-SCC test needs only these two bits of an
    /// edge, so storing them instead of the whole 64-byte `Edge` (which exists
    /// for `witness` to replay, and `witness` runs separately) cuts the graph
    /// from ~500 to ~184 bytes per state and buys about 4x the state budget in
    /// the same RAM.  It changes storage only -- same states, same edges, same
    /// test -- and `--lean-bfs` exists so the two can be diffed against each
    /// other on the same inputs.
    eflag: Vec<u8>,
}

impl Search {
    fn new(m: Model) -> Self {
        Search {
            m,
            idx: FxMap::default(),
            index: Vec::new(),
            low: Vec::new(),
            onstk: Vec::new(),
            comp: Vec::new(),
            tstack: Vec::new(),
            path_depth: Vec::new(),
            cem: Vec::new(),
            fr: Vec::new(),
            edges: Vec::new(),
            buf: Vec::new(),
            states: Vec::new(),
            adj: Vec::new(),
            to_idx: Vec::new(),
            eflag: Vec::new(),
        }
    }

    #[inline]
    fn intern(&mut self, s: St, limit: usize, truncated: &mut bool) -> Option<u32> {
        if let Some(&i) = self.idx.get(&s) {
            return Some(i);
        }
        if self.states.len() >= limit {
            *truncated = true;
            return None;
        }
        let i = self.states.len() as u32;
        self.states.push(s);
        self.idx.insert(s, i);
        self.index.push(u32::MAX);
        self.low.push(0);
        self.onstk.push(false);
        self.comp.push(u32::MAX);
        self.path_depth.push(u32::MAX);
        Some(i)
    }

    fn reset(&mut self) {
        self.idx.clear();
        self.index.clear();
        self.low.clear();
        self.onstk.clear();
        self.comp.clear();
        self.tstack.clear();
        self.path_depth.clear();
        self.cem.clear();
        self.fr.clear();
        self.edges.clear();
        self.states.clear();
        self.adj.clear();
        self.to_idx.clear();
        self.eflag.clear();
    }

    /// Bounded search, **breadth-first**: materialise the reachable quotient
    /// graph up to `limit` states, then run Tarjan over the whole of it and
    /// report a strongly connected component carrying an EndMove edge of each
    /// robot.  This is exactly the search of `proof/l3_check.py`, ported.
    ///
    /// It exists because of what truncation does.  When the budget is not
    /// reached the two passes are equivalent — the graph is complete and the
    /// fair-SCC test is exhaustive either way — but when it is reached they
    /// explore *different* subgraphs of the same graph, and the difference is
    /// large: depth-first runs off down one branch and stores a long thin
    /// sliver, breadth-first keeps the frontier near the initial
    /// configurations, which is where the short cycles are.  Measured on the
    /// three-colour class-L residue, breadth-first refutes a large fraction of
    /// what the depth-first pass at the same budget leaves open.
    ///
    /// Soundness is the same and does not depend on which pass finds the cycle:
    /// every stored edge is a legal transition of the exact model, gathered
    /// configurations are never entered, and a cycle in the quotient is a finite
    /// legal execution from `c` to `phi(c)` with `phi` affine and non-degenerate
    /// (Lemma L1), which Lemma L2 pumps to a fair gather-free infinite
    /// execution.  Dropping the edges that do not fit in the budget only removes
    /// adversary moves, so exhausting the budget reports UNKNOWN and never NO.
    fn run_bfs(&mut self, a: &Algo, limit: usize, lean: bool) -> (Verdict, Stats) {
        self.m.capped.set(false);
        let (v, mut st) = self.run_bfs_inner(a, limit, lean);
        st.capped = self.m.capped.get();
        (v, st)
    }

    fn run_bfs_inner(&mut self, a: &Algo, limit: usize, lean: bool) -> (Verdict, Stats) {
        self.reset();
        let mut st = Stats::default();
        let mut buf = std::mem::take(&mut self.buf);

        for s0 in self.m.inits() {
            if s0.gathered() {
                continue;
            }
            self.intern(s0, limit, &mut st.truncated);
        }
        let mut qi = 0usize;
        while qi < self.states.len() {
            let s = self.states[qi];
            self.m.all_succs(a, &s, &mut buf);
            // `edges` and `to_idx` are pushed in lock step, so one index range
            // serves both; in lean mode `eflag` takes the place of `edges`.
            let base = self.to_idx.len() as u32;
            for e in buf.iter() {
                if let Some(w) = self.intern(e.to, limit, &mut st.truncated) {
                    if lean {
                        self.eflag.push(((e.is_em as u8) << 1) | e.robot);
                    } else {
                        self.edges.push(*e);
                    }
                    self.to_idx.push(w);
                }
            }
            self.adj.push((base, self.to_idx.len() as u32));
            qi += 1;
        }
        st.states = self.states.len() as u64;
        st.how = 3;
        self.buf = buf;

        let ns = self.states.len();
        // Tarjan over the materialised graph
        let mut index = vec![u32::MAX; ns];
        let mut low = vec![0u32; ns];
        let mut onstk = vec![false; ns];
        let mut comp = vec![u32::MAX; ns];
        let mut stack: Vec<u32> = Vec::new();
        let mut frames: Vec<(u32, u32)> = Vec::new();
        let (mut next, mut ncomp) = (0u32, 0u32);
        for s0 in 0..ns as u32 {
            if index[s0 as usize] != u32::MAX {
                continue;
            }
            index[s0 as usize] = next;
            low[s0 as usize] = next;
            next += 1;
            stack.push(s0);
            onstk[s0 as usize] = true;
            frames.push((s0, self.adj[s0 as usize].0));
            while let Some(&mut (v, ref mut ei)) = frames.last_mut() {
                let (_, hi) = self.adj[v as usize];
                if *ei < hi {
                    let w = self.to_idx[*ei as usize];
                    *ei += 1;
                    if index[w as usize] == u32::MAX {
                        index[w as usize] = next;
                        low[w as usize] = next;
                        next += 1;
                        stack.push(w);
                        onstk[w as usize] = true;
                        frames.push((w, self.adj[w as usize].0));
                    } else if onstk[w as usize] && index[w as usize] < low[v as usize] {
                        low[v as usize] = index[w as usize];
                    }
                } else {
                    frames.pop();
                    if let Some(&(pv, _)) = frames.last() {
                        if low[v as usize] < low[pv as usize] {
                            low[pv as usize] = low[v as usize];
                        }
                    }
                    if low[v as usize] == index[v as usize] {
                        let id = ncomp;
                        ncomp += 1;
                        let mark = stack.len();
                        let mut k = mark;
                        loop {
                            k -= 1;
                            let w = stack[k];
                            onstk[w as usize] = false;
                            comp[w as usize] = id;
                            if w == v {
                                break;
                            }
                        }
                        let (mut ea, mut eb) = (false, false);
                        for &m in &stack[k..mark] {
                            let (lo, hi) = self.adj[m as usize];
                            for j in lo as usize..hi as usize {
                                let (is_em, robot) = if lean {
                                    let f = self.eflag[j];
                                    (f & 2 != 0, f & 1)
                                } else {
                                    let e = &self.edges[j];
                                    (e.is_em, e.robot)
                                };
                                if is_em && comp[self.to_idx[j] as usize] == id {
                                    ea |= robot == 0;
                                    eb |= robot == 1;
                                }
                            }
                        }
                        stack.truncate(k);
                        if ea && eb {
                            return (Verdict::Livelock, st);
                        }
                    }
                }
            }
        }
        (Verdict::Unknown, st)
    }

    /// Bounded lasso search.  Depth-first, with two independent detectors:
    ///
    ///  * a back edge to a state on the current DFS path closes a cycle whose
    ///    EndMove counts are read off two running prefix sums in O(1); if both
    ///    robots complete a cycle on it, stop at once — this is the "first
    ///    lasso wins" behaviour, and it fires long before the component around
    ///    it has been explored;
    ///  * Tarjan, which on completing a strongly connected component tests it
    ///    for an internal EndMove edge of each robot.  Any two edges of an SCC
    ///    lie on a common cycle, so this is the complete test within the budget.
    ///
    /// Gathered configurations are never entered, so every cycle found is
    /// gather-free; every state is a normalised configuration, so a cycle is a
    /// finite legal execution from `c` to `phi(c)` with `phi` affine and
    /// non-degenerate.  Lemma L2 then gives a fair gather-free infinite
    /// execution.  Exhausting `limit` reports UNKNOWN.
    fn run(&mut self, a: &Algo, limit: usize) -> (Verdict, Stats) {
        self.m.capped.set(false);
        let (v, mut st) = self.run_inner(a, limit);
        st.capped = self.m.capped.get();
        (v, st)
    }

    fn run_inner(&mut self, a: &Algo, limit: usize) -> (Verdict, Stats) {
        self.reset();
        let mut st = Stats::default();
        let inits = self.m.inits();
        let mut buf = std::mem::take(&mut self.buf);
        let mut next_index = 0u32;
        let mut ncomp = 0u32;

        for s0 in inits {
            if s0.gathered() {
                continue;
            }
            let Some(r) = self.intern(s0, limit, &mut st.truncated) else {
                break;
            };
            if self.index[r as usize] != u32::MAX {
                continue;
            }
            self.index[r as usize] = next_index;
            self.low[r as usize] = next_index;
            next_index += 1;
            self.tstack.push(r);
            self.onstk[r as usize] = true;
            self.path_depth[r as usize] = 0;
            self.cem.clear();
            self.cem.push([0, 0]);
            self.fr.clear();
            self.edges.clear();
            let base = self.edges.len() as u32;
            self.m.all_succs(a, &self.states[r as usize], &mut buf);
            self.edges.extend_from_slice(&buf);
            self.fr.push((r, 0, base, buf.len() as u32));

            while !self.fr.is_empty() {
                let top = self.fr.len() - 1;
                let (v, ei, ebase, ecnt) = self.fr[top];
                if ei < ecnt {
                    self.fr[top].1 += 1;
                    let e = self.edges[(ebase + ei) as usize];
                    let Some(w) = self.intern(e.to, limit, &mut st.truncated) else {
                        continue;
                    };
                    if self.index[w as usize] == u32::MAX {
                        // tree edge
                        self.index[w as usize] = next_index;
                        self.low[w as usize] = next_index;
                        next_index += 1;
                        self.tstack.push(w);
                        self.onstk[w as usize] = true;
                        let d = self.cem.len() as u32; // == top + 1
                        self.path_depth[w as usize] = d;
                        let mut c = self.cem[top];
                        if e.is_em {
                            c[e.robot as usize] += 1;
                        }
                        self.cem.push(c);
                        let base = self.edges.len() as u32;
                        self.m.all_succs(a, &self.states[w as usize], &mut buf);
                        self.edges.extend_from_slice(&buf);
                        self.fr.push((w, 0, base, buf.len() as u32));
                    } else {
                        let dw = self.path_depth[w as usize];
                        if self.m.early_exit && dw != u32::MAX {
                            // back edge: the cycle is path[dw ..= top] + this edge
                            let hi = self.cem[top];
                            let lo = self.cem[dw as usize];
                            let mut c = [hi[0] - lo[0], hi[1] - lo[1]];
                            if e.is_em {
                                c[e.robot as usize] += 1;
                            }
                            if c[0] >= 1 && c[1] >= 1 {
                                st.states = self.states.len() as u64;
                                st.how = 1;
                                self.buf = buf;
                                return (Verdict::Livelock, st);
                            }
                        }
                        if self.onstk[w as usize] && self.index[w as usize] < self.low[v as usize] {
                            self.low[v as usize] = self.index[w as usize];
                        }
                    }
                } else {
                    self.fr.pop();
                    self.cem.pop();
                    self.path_depth[v as usize] = u32::MAX;
                    if let Some(&(pv, _, _, _)) = self.fr.last() {
                        if self.low[v as usize] < self.low[pv as usize] {
                            self.low[pv as usize] = self.low[v as usize];
                        }
                    }
                    // the successors of `v` are no longer needed
                    self.edges.truncate(ebase as usize);
                    if self.low[v as usize] == self.index[v as usize] {
                        let id = ncomp;
                        ncomp += 1;
                        let mark = self.tstack.len();
                        let mut k = mark;
                        loop {
                            k -= 1;
                            let w = self.tstack[k];
                            self.onstk[w as usize] = false;
                            self.comp[w as usize] = id;
                            if w == v {
                                break;
                            }
                        }
                        let members: Vec<u32> = self.tstack[k..mark].to_vec();
                        self.tstack.truncate(k);
                        let nontrivial = members.len() > 1 || {
                            self.m.all_succs(a, &self.states[members[0] as usize], &mut buf);
                            let s = self.states[members[0] as usize];
                            buf.iter().any(|e| e.to == s)
                        };
                        if nontrivial {
                            let (mut ea, mut eb) = (false, false);
                            for &m in &members {
                                self.m.all_succs(a, &self.states[m as usize], &mut buf);
                                for e in buf.iter() {
                                    if !e.is_em {
                                        continue;
                                    }
                                    let Some(&t) = self.idx.get(&e.to) else { continue };
                                    if self.comp[t as usize] == id {
                                        if e.robot == 0 {
                                            ea = true;
                                        } else {
                                            eb = true;
                                        }
                                    }
                                }
                                if ea && eb {
                                    break;
                                }
                            }
                            if ea && eb {
                                st.states = self.states.len() as u64;
                                st.how = 2;
                                self.buf = buf;
                                return (Verdict::Livelock, st);
                            }
                        }
                    }
                }
            }
        }
        st.states = self.states.len() as u64;
        self.buf = buf;
        (Verdict::Unknown, st)
    }
}

// --------------------------------------------------------------- the pipeline

#[derive(Clone, Copy)]
struct Opts {
    light: Light,
    no_colocated: bool,
    /// escalating state budgets for the ASYNC stage, full flight mask
    budgets: [usize; 4],
    nbudgets: usize,
    /// budget of the final pass with the restricted flight mask; 0 disables it
    final_budget: usize,
    /// the restricted mask of that final pass
    final_mask: u8,
    skip_sync: bool,
    skip_async: bool,
    skip_bfs: bool,
    skip_dfs: bool,
    lean_bfs: bool,
    flight_mask: u8,
    early_exit: bool,
    /// largest graph `witness_escalating` will rebuild to recover a lasso.  A
    /// certificate it fails to extract costs a pattern, never a verdict.
    witness_ceiling: usize,
}

impl Opts {
    /// Does the search run against the WHOLE adversary of the model this
    /// campaign is about?  This is the predicate `exh` is gated on, and it has
    /// to name every flag that removes adversary choices, not just the flight
    /// mask: exhausting a graph from which moves have been deleted is
    /// exhausting a subgraph, and a subgraph carries no budget-independence
    /// claim about the full model.  `--no-colocated` deletes the Looks that
    /// catch the other robot at the observer's own point (see `Model::succs`),
    /// so it belongs here exactly as `--flight-keep` does.
    ///
    /// A restriction stays harmless for a NO — the removed edges are edges, and
    /// a fair cycle among the ones that remain is still a fair cycle of the
    /// full model — and is fatal for `exh`.  The two directions are not the
    /// same, which is the mistake this function exists to prevent.
    fn full_adversary(&self) -> bool {
        self.flight_mask == FULL_FLIGHT_MASK && !self.no_colocated
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stage {
    Fsync,
    Ssync,
    /// the depth-first lasso search of the exact ASYNC model
    Async,
    /// the breadth-first graph-materialisation pass over the same model
    AsyncBfs,
    /// the final breadth-first pass with the flight sampling restricted
    AsyncKeep,
    None,
}

/// Why a candidate ended up undecided.  This is the distinction
/// `campaign/RESULTS.md` §2.5 says must stay visible, so it is carried on every
/// survivor and counted separately in every progress line and summary.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mark {
    /// the reachable quotient graph was built in full, against the FULL
    /// adversary (`Opts::full_adversary`), and every strongly connected
    /// component was tested.  No larger budget changes this answer.  This is
    /// the only marker that means "the checker looked".
    Exh,
    /// the reachable graph was exhausted, but against a RESTRICTED adversary
    /// (`--flight-keep` or `--no-colocated`), so it is a subgraph of the full
    /// model's and nothing follows about the full model.  Distinct from `Exh`
    /// on purpose: `exh` claims budget-independence and this does not.
    RExh,
    /// the state budget ran out: the search saw a strict subgraph
    Trunc,
    /// `COORD_CAP` dropped a successor: the search saw a strict subgraph, and
    /// no budget closes the hole
    Cap,
}

impl Mark {
    fn tag(self) -> &'static str {
        match self {
            Mark::Exh => "exh",
            Mark::RExh => "rexh",
            Mark::Trunc => "trunc",
            Mark::Cap => "cap",
        }
    }
}

struct Outcome {
    verdict: Verdict,
    stage: Stage,
    /// how an UNDECIDED ended.  Meaningless, and never read, for a LIVELOCK.
    mark: Mark,
    states: u64,
    /// the state budget the pass that produced this verdict ran at.  A
    /// certificate must be replayed at the budget and mask that found the
    /// lasso, not at the largest configured budget: rebuilding the graph at a
    /// budget far above the one that was needed is enormously more expensive
    /// and can run out of memory for nothing.
    budget: usize,
}

/// Decide one algorithm, cheapest stage first.
///
/// Soundness, restated where it is easiest to break: every `Livelock` returned
/// here is backed by a fair gather-free cycle in a graph all of whose edges are
/// legal transitions of the exact model, so it is a refutation.  Every other
/// return is `Unknown`, which asserts nothing whatsoever — in particular
/// running out of budget returns `Unknown` with `Mark::Trunc`, never a NO.
fn decide(sr: &mut Search, a: &Algo, o: &Opts) -> Outcome {
    let no = |stage, states, budget| Outcome {
        verdict: Verdict::Livelock,
        stage,
        mark: Mark::Exh,
        states,
        budget,
    };
    if !o.skip_sync {
        // Stages 1 and 2 are exact and light-independent: a fully synchronous
        // or semi-synchronous execution is a legal asynchronous one in which no
        // Look ever overlaps a write, so their livelocks are real under atomic,
        // regular and safe lights alike.  They settle 98.7% of the four-colour
        // space and 99.98% of the five-colour one -- which is not the same as
        // taking most of the time, and measured here it is not: with safe
        // lights they are 2.2% of the four-colour cost and 31% of the
        // five-colour one, because each of the few candidates that get past
        // them costs a large fraction of a millisecond.  See README.md,
        // "Measured cost".
        if fsync_livelock(a) {
            return no(Stage::Fsync, 0, o.budgets[0]);
        }
        if ssync_livelock(a) {
            return no(Stage::Ssync, 0, o.budgets[0]);
        }
    }
    if o.skip_async {
        // nothing was searched, so "undecided" here means "cut off", not
        // "looked at and not refuted"
        return Outcome {
            verdict: Verdict::Unknown,
            stage: Stage::None,
            mark: Mark::Trunc,
            states: 0,
            budget: 0,
        };
    }

    // `mark` and `states` describe the largest search that ran at the mask the
    // run was configured with.  The final restricted-mask pass below never
    // writes to them: exhausting a further-restricted graph says nothing about
    // the graph the rest of the run searched.
    let mut mark = Mark::Trunc;
    let mut states = 0u64;
    // Exhausting the graph is only budget-independent evidence about the model
    // the campaign is about when the search had the whole adversary available.
    // Under a restricted --flight-keep, or under --no-colocated, it is a
    // statement about a weaker model, and is marked as such.  Both flags are
    // tested, via Opts::full_adversary; testing only the mask was a real defect
    // that marked 42 of the three-colour regular space `exh`, 35 of which this
    // same program refutes outright once the flag is dropped.
    let exhausted = if o.full_adversary() { Mark::Exh } else { Mark::RExh };

    sr.m.flight_mask = o.flight_mask;
    for b in 0..o.nbudgets {
        // depth-first first: it stops at the first lasso, usually long before
        // the component around it has been built
        if !o.skip_dfs {
            let (v, st) = sr.run(a, o.budgets[b]);
            if v == Verdict::Livelock {
                return no(Stage::Async, st.states, o.budgets[b]);
            }
            if !st.truncated && !st.capped {
                // The whole reachable graph was built and every SCC tested.  No
                // larger budget can help, and neither can the restricted pass
                // below: restricting the mask only removes Look choices, so its
                // graph is a subgraph of this one and cannot hold a fair SCC
                // this search did not see.  Whether that settles anything about
                // the FULL model is a separate question, and it is the one
                // `exhausted` answers.
                return Outcome {
                    verdict: v,
                    stage: Stage::None,
                    mark: exhausted,
                    states: st.states,
                    budget: o.budgets[b],
                };
            }
            states = st.states;
            mark = if st.truncated { Mark::Trunc } else { Mark::Cap };
        }
        if !o.skip_bfs {
            let (v, st) = sr.run_bfs(a, o.budgets[b], o.lean_bfs);
            if v == Verdict::Livelock {
                return no(Stage::AsyncBfs, st.states, o.budgets[b]);
            }
            if !st.truncated && !st.capped {
                return Outcome {
                    verdict: v,
                    stage: Stage::None,
                    mark: exhausted,
                    states: st.states,
                    budget: o.budgets[b],
                };
            }
            states = st.states;
            mark = if st.truncated { Mark::Trunc } else { Mark::Cap };
        }
        // Cheapest first: after the smallest full-mask budget has failed, the
        // restricted pass is the cheaper of the two remaining moves, because
        // its quotient graph is very much smaller than the full one at the same
        // budget.  It runs before the larger full-mask budgets for that reason
        // and for no other; the order changes only the cost and which stage
        // gets the credit, never a verdict.
        if b == 0 && o.final_budget > 0 && o.final_mask != o.flight_mask {
            // The last pass of `scripts/classify.sh`: a Look may only catch the
            // other robot at the sampled fractions left in `final_mask` (by
            // default the fraction 0 alone, i.e. the point it is leaving from).
            // That is a SUBSET of the seven, so it only removes adversary moves
            // and a LIVELOCK stays sound; the quotient graph collapses, so the
            // same budget reaches far deeper into it.  This is the pass that
            // emptied the three-colour residue.
            sr.m.flight_mask = o.final_mask;
            let (v, st) = sr.run_bfs(a, o.final_budget, true);
            sr.m.flight_mask = o.flight_mask;
            if v == Verdict::Livelock {
                return no(Stage::AsyncKeep, st.states, o.final_budget);
            }
        }
    }

    Outcome {
        verdict: Verdict::Unknown,
        stage: Stage::None,
        mark,
        states,
        budget: o.budgets[o.nbudgets - 1],
    }
}

fn mk_search(n: u32, o: &Opts) -> Search {
    Search::new(Model {
        capped: std::cell::Cell::new(false),
        n,
        light: o.light,
        no_colocated: o.no_colocated,
        flight_mask: o.flight_mask,
        early_exit: o.early_exit,
    })
}

/// Extract an explicit, replayable lasso for a LIVELOCK.
///
/// `witness` rebuilds the graph breadth-first, so it does not always see the
/// cycle the depth-first pass closed at the same budget: depth-first runs off
/// down one branch, breadth-first keeps to the frontier, and at a budget that
/// truncates they hold different subgraphs.  The budget is therefore escalated
/// until the lasso comes out or the ceiling is reached.
///
/// A failure here costs a certificate, never a verdict: the LIVELOCK was
/// established by a fair gather-free cycle in the search's own graph, whose
/// edges are legal transitions either way.  But a refutation nobody can replay
/// is worth less than one anybody can, so it is worth the retries.
/// It starts at the number of states the deciding pass actually used, not at
/// its budget.  `campaign_dual` started at the budget and `lasso_check` uses
/// the largest configured budget outright, which on this population costs
/// 260 ms per certificate because it rebuilds a 400 000-state graph to recover
/// a lasso the search closed after 85.  Measured here over the residue, the
/// escalating form is about forty times cheaper and finds the same lassos --
/// it is the same function at a different starting point, so it cannot find a
/// lasso that is not there.
fn witness_escalating(a: &Algo, o: &Opts, n: u32, out: &Outcome) -> Option<Cert> {
    let mask = if out.stage == Stage::AsyncKeep { o.final_mask } else { o.flight_mask };
    let ceiling = o.witness_ceiling.max(1000);
    let mut b = (out.states as usize * 2).clamp(1000, ceiling);
    loop {
        if let Some(c) = witness(a, o, n, b, mask) {
            return Some(c);
        }
        if b >= ceiling {
            return None;
        }
        b = (b * 8).min(ceiling);
    }
}

// ------------------------------------------------------------ the enumeration

/// Where the candidates come from.  The campaign uses `Pattern`; `--selftest`
/// also needs `Digits`, because three of the ground truths live in the
/// unrestricted spaces rather than in the cyclic phase rule.
#[derive(Clone, Copy)]
enum Source {
    /// the cyclic phase rule at `n` colours and the given level
    Pattern { n: u32, level: Level },
    /// the unrestricted space, `3n` actions per rule, optionally reduced to one
    /// representative per colour-permutation orbit
    Digits { n: u32, class_l: bool, canonical: bool },
}

impl Source {
    fn colors(&self) -> u32 {
        match *self {
            Source::Pattern { n, .. } => n,
            Source::Digits { n, .. } => n,
        }
    }
    fn class_l(&self) -> bool {
        match *self {
            Source::Pattern { .. } => true,
            Source::Digits { class_l, .. } => class_l,
        }
    }
    fn space(&self) -> u128 {
        match *self {
            Source::Pattern { n, level } => Algo::pattern_count(n, level),
            Source::Digits { n, class_l, .. } => {
                (3 * n as u128).pow(Algo::nrules(n, class_l) as u32)
            }
        }
    }
    fn describe(&self) -> String {
        match *self {
            Source::Pattern { n, level } => {
                format!("cyclic phase rule, {n} colours, level {level:?} (class L)")
            }
            Source::Digits { n, class_l, canonical } => format!(
                "unrestricted space, {n} colours, {}{}",
                if class_l { "class L" } else { "distance-aware" },
                if canonical { ", canonical representatives" } else { ", every algorithm" }
            ),
        }
    }
    /// The `i`-th algorithm, or `None` when `i` is skipped by the canonical
    /// filter.  `digits` is scratch owned by the caller so the hot loop does
    /// not allocate.
    #[inline]
    fn algo(
        &self,
        i: u64,
        digits: &mut [u32],
        perms: &[Vec<u32>],
        inv: &[Vec<u32>],
    ) -> Option<Algo> {
        match *self {
            Source::Pattern { n, level } => Some(Algo::pattern(n, level, i)),
            Source::Digits { n, class_l, canonical } => {
                let nact = 3 * n as u64;
                let mut v = i;
                for d in digits.iter_mut() {
                    *d = (v % nact) as u32;
                    v /= nact;
                }
                let a = Algo::from_digits(n, class_l, digits);
                if canonical && !a.is_canonical(perms, inv) {
                    return None;
                }
                Some(a)
            }
        }
    }
}

/// Everything the sweep counts.  `considered <= scanned` — they differ only
/// when the source skips indices, which the cyclic phase rule never does and
/// the canonical-orbit sources of `--selftest` do — and
/// `fsync + ssync + dfs + bfs + keep + exh + rexh + trunc + cap == considered`,
/// which is asserted at the end of every run, so a stage that stops being
/// accounted for is a loud failure rather than a silent understatement of the
/// NO side.  `scanned` itself is measured and asserted against the shard width
/// (`campaign/RESULTS.md` §2.5(2)).
#[derive(Default, Clone, Copy)]
struct Counts {
    scanned: u64,
    considered: u64,
    fsync: u64,
    ssync: u64,
    dfs: u64,
    bfs: u64,
    keep: u64,
    exh: u64,
    rexh: u64,
    trunc: u64,
    cap: u64,
}

impl Counts {
    fn add(&mut self, o: &Counts) {
        self.scanned += o.scanned;
        self.considered += o.considered;
        self.fsync += o.fsync;
        self.ssync += o.ssync;
        self.dfs += o.dfs;
        self.bfs += o.bfs;
        self.keep += o.keep;
        self.exh += o.exh;
        self.rexh += o.rexh;
        self.trunc += o.trunc;
        self.cap += o.cap;
    }
    fn refuted(&self) -> u64 {
        self.fsync + self.ssync + self.dfs + self.bfs + self.keep
    }
    /// the eleven fields, in the order a checkpoint file would store them.
    /// `campaign_cover` checkpoints per apart part and uses `ApartCounts`
    /// instead, so this and its inverse are kept only to stay a transcription
    /// of `campaign_dual`.
    #[allow(dead_code)]
    fn fields(&self) -> [u64; 11] {
        [
            self.scanned, self.considered, self.fsync, self.ssync, self.dfs, self.bfs,
            self.keep, self.exh, self.rexh, self.trunc, self.cap,
        ]
    }
    #[allow(dead_code)]
    fn from_fields(f: &[u64]) -> Counts {
        Counts {
            scanned: f[0], considered: f[1], fsync: f[2], ssync: f[3], dfs: f[4], bfs: f[5],
            keep: f[6], exh: f[7], rexh: f[8], trunc: f[9], cap: f[10],
        }
    }
    fn survivors(&self) -> u64 {
        self.exh + self.rexh + self.trunc + self.cap
    }
    fn record(&mut self, out: &Outcome) {
        self.considered += 1;
        match (out.verdict, out.stage) {
            (Verdict::Livelock, Stage::Fsync) => self.fsync += 1,
            (Verdict::Livelock, Stage::Ssync) => self.ssync += 1,
            (Verdict::Livelock, Stage::Async) => self.dfs += 1,
            (Verdict::Livelock, Stage::AsyncBfs) => self.bfs += 1,
            (Verdict::Livelock, Stage::AsyncKeep) => self.keep += 1,
            // A LIVELOCK must never reach this arm: every stage that can
            // produce one is named above, and an unnamed one would be counted
            // as a survivor, which overstates what survived.
            (Verdict::Livelock, Stage::None) => panic!(
                "a livelock with no stage: the accounting has fallen out of \
                 step with the pipeline"
            ),
            (Verdict::Unknown, _) => match out.mark {
                Mark::Exh => self.exh += 1,
                Mark::RExh => self.rexh += 1,
                Mark::Trunc => self.trunc += 1,
                Mark::Cap => self.cap += 1,
            },
        }
    }
    fn check(&self, what: &str) {
        assert_eq!(
            self.refuted() + self.survivors(),
            self.considered,
            "{what}: the verdicts do not account for every algorithm considered"
        );
    }
}

/// Single-threaded scan of `[lo, hi)`, appending survivors to `sink`.  Used by
/// `--selftest` and by each worker of the campaign.
fn scan_range(
    src: &Source,
    o: &Opts,
    sr: &mut Search,
    lo: u64,
    hi: u64,
    perms: &[Vec<u32>],
    inv: &[Vec<u32>],
    digits: &mut [u32],
    mut sink: impl FnMut(&Algo, &Outcome),
) -> Counts {
    let mut c = Counts::default();
    for i in lo..hi {
        c.scanned += 1;
        let Some(a) = src.algo(i, digits, perms, inv) else { continue };
        let out = decide(sr, &a, o);
        c.record(&out);
        if out.verdict == Verdict::Unknown {
            sink(&a, &out);
        }
    }
    c
}

/// Multi-threaded scan of a whole `Source`, with no checkpointing: the
/// selftest's driver.  The campaign's own driver is `run_campaign`, which adds
/// sharding, checkpoint/resume and progress reporting.
fn sweep_all(src: &Source, o: &Opts, threads: usize) -> (Counts, Vec<String>) {
    let space = src.space();
    assert!(space <= u64::MAX as u128, "space does not fit in a u64 index");
    let space = space as u64;
    let n = src.colors();
    let (perms, inv) = permutations(n);
    let nrules = Algo::nrules(n, src.class_l());
    let next = AtomicU64::new(0);
    let total = Mutex::new(Counts::default());
    let survivors: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let chunk = (space / (threads as u64 * 64)).clamp(1024, 1 << 20);
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut sr = mk_search(n, o);
                let mut digits = vec![0u32; nrules];
                let mut local = Counts::default();
                let mut mine: Vec<String> = Vec::new();
                loop {
                    let from = next.fetch_add(chunk, Ordering::Relaxed);
                    if from >= space {
                        break;
                    }
                    let to = (from + chunk).min(space);
                    let c = scan_range(
                        src,
                        o,
                        &mut sr,
                        from,
                        to,
                        &perms,
                        &inv,
                        &mut digits,
                        |a, _| mine.push(a.code()),
                    );
                    local.add(&c);
                }
                total.lock().unwrap().add(&local);
                survivors.lock().unwrap().extend(mine);
            });
        }
    });
    let c = *total.lock().unwrap();
    c.check(&src.describe());
    let mut s = survivors.into_inner().unwrap();
    s.sort();
    (c, s)
}

// ------------------------------------------------------- explicit certificates
//
// The sweep only needs a yes/no.  For validation we also want the lasso as an
// explicit list of events with exact rational observations, in the format of
// `proof/certificate.json`, so that `proof/check_certificate.py` — which shares
// no code with this file and re-derives the model from the paper — can replay
// it.

#[derive(Clone, Copy)]
struct Ev {
    robot: u8,
    kind: u8, // the phase that was performed
    seen_col: u8,
    /// index into `SAMPLES` for a Look; 0 otherwise.  `campaign_dual` did not
    /// keep this, because it only ever replayed a certificate against the
    /// algorithm that produced it.  The covering mechanism replays one against
    /// every algorithm a pattern covers, so the event list has to determine the
    /// observation on its own.
    sample: u8,
}

struct Cert {
    init: [(i128, u32); 2],
    prefix: Vec<Ev>,
    loopv: Vec<Ev>,
    /// the exact observed position of each Look, in order (prefix then loop)
    obs: Vec<(i128, i128)>,
    /// which co-located rules the replay actually consulted, as a bitmask of
    /// `me * n + other`.  THE pattern: a bit is set exactly when some Look of
    /// this execution observed the other robot at the looker's own position,
    /// decided in exact rationals by `p == rq[i].pos`.  Everything the sweep
    /// reports NO without running the checker rests on this mask being complete.
    coloc: u16,
}

/// Exact replay in rationals, to recover the observations of a lasso.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Q {
    n: i128,
    d: i128,
}
impl Q {
    fn new(n: i128, d: i128) -> Q {
        let (mut n, mut d) = (n, d);
        if d < 0 {
            n = -n;
            d = -d;
        }
        let (mut a, mut b) = (n.abs(), d);
        while b != 0 {
            let t = a % b;
            a = b;
            b = t;
        }
        if a > 1 {
            n /= a;
            d /= a;
        }
        Q { n, d }
    }
    fn int(n: i128) -> Q {
        Q { n, d: 1 }
    }
    fn add(self, o: Q) -> Q {
        Q::new(self.n * o.d + o.n * self.d, self.d * o.d)
    }
    fn mul(self, o: Q) -> Q {
        Q::new(self.n * o.n, self.d * o.d)
    }
}

#[derive(Clone, Copy)]
struct RQ {
    pos: Q,
    dest: Q,
    land: Q,
    col: u32,
    ncol: u32,
    ph: u8,
}

/// Re-run the search keeping the explored graph, then extract a lasso: a path
/// from an initial configuration into a fair gather-free cycle, replayed in
/// exact rationals so that every observation is explicit.
fn witness(a: &Algo, opts: &Opts, n: u32, limit: usize, flight_mask: u8) -> Option<Cert> {
    let m = Model { capped: std::cell::Cell::new(false), n, light: opts.light, no_colocated: opts.no_colocated, flight_mask, early_exit: true };
    let mut idx: FxMap<St, u32> = FxMap::default();
    let mut states: Vec<St> = Vec::new();
    let mut edges: Vec<Vec<Edge>> = Vec::new();
    let mut queue = std::collections::VecDeque::new();
    let mut init_ids = Vec::new();
    for s in &m.inits() {
        if s.gathered() || idx.contains_key(s) {
            continue;
        }
        let w = states.len() as u32;
        idx.insert(*s, w);
        init_ids.push(w);
        states.push(*s);
        edges.push(Vec::new());
        queue.push_back(w);
    }
    let mut buf = Vec::new();
    while let Some(v) = queue.pop_front() {
        m.all_succs(a, &states[v as usize], &mut buf);
        for e in buf.iter() {
            let w = match idx.get(&e.to) {
                Some(&w) => w,
                None => {
                    if states.len() >= limit {
                        continue;
                    }
                    let w = states.len() as u32;
                    idx.insert(e.to, w);
                    states.push(e.to);
                    edges.push(Vec::new());
                    queue.push_back(w);
                    w
                }
            };
            edges[v as usize].push(*e);
            let _ = w;
        }
    }
    let ns = states.len();
    let mut comp = vec![u32::MAX; ns];
    tarjan_comps(ns, &edges, &idx, &mut comp);
    let mut target: Option<u32> = None;
    {
        // FxMap, not std's HashMap: `RandomState` is seeded per process, so
        // taking the first fair component out of a std map made the emitted
        // certificate differ between runs of the SAME binary.  The verdicts
        // never depended on it, but "re-run it and get that certificate back"
        // is the whole point of a certificate.
        let mut has: FxMap<u32, (bool, bool)> = FxMap::default();
        for v in 0..ns {
            for e in &edges[v] {
                if !e.is_em {
                    continue;
                }
                let Some(&w) = idx.get(&e.to) else { continue };
                if comp[w as usize] == comp[v] {
                    let h = has.entry(comp[v]).or_insert((false, false));
                    if e.robot == 0 {
                        h.0 = true;
                    } else {
                        h.1 = true;
                    }
                }
            }
        }
        // lowest component id, so the choice does not depend on map order at all
        for (c, (x, y)) in has {
            if x && y && target.map_or(true, |t| c < t) {
                target = Some(c);
            }
        }
    }
    let target = target?;
    // shortest path from an initial configuration into that component
    let stem: Vec<(u32, Edge)> = {
        let mut prev: FxMap<u32, (u32, Edge)> = FxMap::default();
        let mut q = std::collections::VecDeque::new();
        let mut seen = vec![false; ns];
        let mut found: Option<u32> = None;
        for &s in &init_ids {
            seen[s as usize] = true;
            q.push_back(s);
            if comp[s as usize] == target {
                found = Some(s);
                break;
            }
        }
        while found.is_none() {
            let Some(v) = q.pop_front() else { break };
            for e in &edges[v as usize] {
                let Some(&w) = idx.get(&e.to) else { continue };
                if seen[w as usize] {
                    continue;
                }
                seen[w as usize] = true;
                prev.insert(w, (v, *e));
                if comp[w as usize] == target {
                    found = Some(w);
                    break;
                }
                q.push_back(w);
            }
        }
        let f = found?;
        let mut path = Vec::new();
        let mut c = f;
        while let Some(&(p, e)) = prev.get(&c) {
            path.push((p, e));
            c = p;
        }
        path.reverse();
        path
    };
    let start = stem
        .last()
        .and_then(|(_, e)| idx.get(&e.to).copied())
        .unwrap_or_else(|| (0..ns as u32).find(|&v| comp[v as usize] == target).unwrap());
    // inside the component: reach an EndMove of robot 0, then of robot 1, then
    // come back to `start`
    let walk = |from: u32, goal: &dyn Fn(&Edge) -> bool| -> Option<Vec<(u32, Edge)>> {
        let mut prev: FxMap<u32, (u32, Edge)> = FxMap::default();
        let mut q = std::collections::VecDeque::new();
        let mut seen = vec![false; ns];
        seen[from as usize] = true;
        q.push_back(from);
        while let Some(v) = q.pop_front() {
            for e in &edges[v as usize] {
                let Some(&w) = idx.get(&e.to) else { continue };
                if comp[w as usize] != target {
                    continue;
                }
                if goal(e) {
                    let mut path = vec![(v, *e)];
                    let mut c = v;
                    while let Some(&(p, pe)) = prev.get(&c) {
                        path.push((p, pe));
                        c = p;
                    }
                    path.reverse();
                    return Some(path);
                }
                if seen[w as usize] {
                    continue;
                }
                seen[w as usize] = true;
                prev.insert(w, (v, *e));
                q.push_back(w);
            }
        }
        None
    };
    let mut cyc: Vec<(u32, Edge)> = Vec::new();
    let mut at = start;
    for want in [0u8, 1u8] {
        let seg = walk(at, &|e| e.is_em && e.robot == want)?;
        at = *idx.get(&seg.last().unwrap().1.to)?;
        cyc.extend(seg);
    }
    if at != start {
        let back = walk(at, &|e| idx.get(&e.to) == Some(&start))?;
        cyc.extend(back);
    }
    // exact replay
    let s0 = states[if stem.is_empty() { start } else { stem[0].0 } as usize];
    let mut c = Cert {
        init: [
            (s0.pos(0) as i128, s0.col(0)),
            (s0.pos(1) as i128, s0.col(1)),
        ],
        prefix: Vec::new(),
        loopv: Vec::new(),
        obs: Vec::new(),
        coloc: 0,
    };
    let rq0 = |p: i64, col: u32| RQ {
        pos: Q::int(p as i128),
        dest: Q::int(p as i128),
        land: Q::int(p as i128),
        col,
        ncol: col,
        ph: PH_LOOK,
    };
    let mut rq = [rq0(s0.pos(0), s0.col(0)), rq0(s0.pos(1), s0.col(1))];
    let emit = |rq: &mut [RQ; 2], e: &Edge, obs: &mut Vec<(i128, i128)>, coloc: &mut u16| -> Ev {
        let i = e.robot as usize;
        let o = 1 - i;
        let ph = rq[i].ph;
        match ph {
            PH_LOOK => {
                let k = SAMPLES[e.sample as usize] as i128;
                let p = rq[o]
                    .pos
                    .mul(Q::new(12 - k, 12))
                    .add(rq[o].land.mul(Q::new(k, 12)));
                obs.push((p.n, p.d));
                let same = p == rq[i].pos;
                if same {
                    // the one line the covering mechanism stands on
                    *coloc |= 1u16 << (rq[i].col * a.n + e.seen_col as u32);
                }
                let (nc, mv) = a.get(same, rq[i].col, e.seen_col as u32);
                rq[i].ncol = nc;
                rq[i].dest = match mv {
                    M_STAY => rq[i].pos,
                    M_HALF => rq[i].pos.add(p).mul(Q::new(1, 2)),
                    _ => p,
                };
                rq[i].ph = PH_BW;
            }
            PH_BW => rq[i].ph = PH_EW,
            PH_EW => {
                rq[i].col = rq[i].ncol;
                rq[i].ph = PH_BM;
            }
            PH_BM => {
                rq[i].land = rq[i].dest;
                rq[i].ph = PH_EM;
            }
            _ => {
                rq[i].pos = rq[i].land;
                rq[i].dest = rq[i].land;
                rq[i].ph = PH_LOOK;
            }
        }
        Ev { robot: e.robot, kind: ph, seen_col: e.seen_col, sample: e.sample }
    };
    let mut coloc = 0u16;
    for (_, e) in &stem {
        let ev = emit(&mut rq, e, &mut c.obs, &mut coloc);
        c.prefix.push(ev);
    }
    for (_, e) in &cyc {
        let ev = emit(&mut rq, e, &mut c.obs, &mut coloc);
        c.loopv.push(ev);
    }
    c.coloc = coloc;
    Some(c)
}

fn tarjan_comps(ns: usize, edges: &[Vec<Edge>], idx: &FxMap<St, u32>, comp: &mut [u32]) {
    let mut index = vec![u32::MAX; ns];
    let mut low = vec![0u32; ns];
    let mut onstk = vec![false; ns];
    let mut stack: Vec<u32> = Vec::new();
    let (mut next, mut ncomp) = (0u32, 0u32);
    for s0 in 0..ns {
        if index[s0] != u32::MAX {
            continue;
        }
        let mut frames = vec![(s0 as u32, 0usize)];
        index[s0] = next;
        low[s0] = next;
        next += 1;
        stack.push(s0 as u32);
        onstk[s0] = true;
        while let Some(&mut (v, ref mut i)) = frames.last_mut() {
            if *i < edges[v as usize].len() {
                let w = idx[&edges[v as usize][*i].to];
                *i += 1;
                if index[w as usize] == u32::MAX {
                    index[w as usize] = next;
                    low[w as usize] = next;
                    next += 1;
                    stack.push(w);
                    onstk[w as usize] = true;
                    frames.push((w, 0));
                } else if onstk[w as usize] && index[w as usize] < low[v as usize] {
                    low[v as usize] = index[w as usize];
                }
            } else {
                frames.pop();
                if let Some(&(pv, _)) = frames.last() {
                    if low[v as usize] < low[pv as usize] {
                        low[pv as usize] = low[v as usize];
                    }
                }
                if low[v as usize] == index[v as usize] {
                    let id = ncomp;
                    ncomp += 1;
                    loop {
                        let w = stack.pop().unwrap();
                        onstk[w as usize] = false;
                        comp[w as usize] = id;
                        if w == v {
                            break;
                        }
                    }
                }
            }
        }
    }
}

const KINDS: [&str; 5] = ["L", "BW", "EW", "BM", "EM"];

/// JSON in the format of `proof/certificate.json`, for two-colour apart-rule-sets.
fn cert_json(a: &Algo, c: &Cert) -> String {
    // the apart table as an n x n array of [new colour, move]; at two colours
    // this is exactly the `apart` field of proof/certificate.json
    let cell = |me: u32, ot: u32| {
        let (nc, mv) = a.get(false, me, ot);
        format!("[{nc},{mv}]")
    };
    let apart = format!(
        "[{}]",
        (0..a.n)
            .map(|me| format!(
                "[{}]",
                (0..a.n).map(|ot| cell(me, ot)).collect::<Vec<_>>().join(",")
            ))
            .collect::<Vec<_>>()
            .join(",")
    );
    let scell = |me: u32, ot: u32| {
        let (nc, mv) = a.get(true, me, ot);
        format!("[{nc},{mv}]")
    };
    let same = format!(
        "[{}]",
        (0..a.n)
            .map(|me| format!(
                "[{}]",
                (0..a.n).map(|ot| scell(me, ot)).collect::<Vec<_>>().join(",")
            ))
            .collect::<Vec<_>>()
            .join(",")
    );
    let mut oi = 0usize;
    let mut ev_json = |e: &Ev| -> String {
        if e.kind == PH_LOOK {
            let (pn, pd) = c.obs[oi];
            oi += 1;
            format!(
                "{{\"r\": {}, \"k\": \"L\", \"c\": {}, \"p\": [{}, {}]}}",
                e.robot, e.seen_col, pn, pd
            )
        } else {
            format!("{{\"r\": {}, \"k\": \"{}\"}}", e.robot, KINDS[e.kind as usize])
        }
    };
    let pre: Vec<String> = c.prefix.iter().map(&mut ev_json).collect();
    let lp: Vec<String> = c.loopv.iter().map(&mut ev_json).collect();
    format!(
        "{{\"code\": \"{}\", \"n\": {}, \"apart\": {}, \"same\": {}, \
         \"init\": [[{}, 1, {}], [{}, 1, {}]], \
         \"prefix\": [{}], \"loop\": [{}]}}",
        a.code(),
        a.n,
        apart,
        same,
        c.init[0].0,
        c.init[0].1,
        c.init[1].0,
        c.init[1].1,
        pre.join(", "),
        lp.join(", ")
    )
}

// ------------------------------------------------- the OVER-approximating side
//
// Everything above decides NO.  To decide YES we need the other checker, and
// its answer is the one that is a theorem about the algorithm: a PASS of
// `fast_check` is a proof that the algorithm solves rendezvous.
//
// This module is `src/bin/fast_check.rs` transcribed: `end_move`, `fsync_round`,
// `ssync_single`, `check_fsync`, `check_ssync`, `has_bad_scc`, `mk` and
// `Checker` are that file's, unchanged except for dropping the model kinds this
// campaign does not use (only `Full` occurs here) and the witness printer.
//
// It is a DIFFERENT model from the one above: positions are abstracted to
// SAME / NEAR / FAR and a move that is overtaken becomes MISS.  That
// abstraction gives the adversary more behaviours than the continuous model
// has, which is exactly why a PASS is sound and a failure means nothing.  The
// two must not be mixed: importing MISS or SAME/NEAR/FAR into the search above
// would make every NO worthless, and importing the continuous model here would
// make every YES worthless.

mod over {
    use super::{Algo, Light, M_HALF, M_OTHER, M_STAY};

    const SAME: u32 = 0;
    const NEAR: u32 = 1;
    const FAR: u32 = 2;

    // Phases of a Look-Compute-Move cycle; the value is the *next* step the
    // robot will execute, exactly like `phase[]` in the Promela schedulers.
    const P_LOOK: u32 = 0;
    const P_BCOMP: u32 = 1;
    const P_ECOMP: u32 = 2;
    const P_BMOVE: u32 = 3;
    const P_EMOVE: u32 = 4;

    const MAXCOLORS: usize = 8;
    /// A Look under safe lights yields one successor per colour, for each of
    /// the two robots -- and, with `flight_aware`, for each of the two
    /// distances the Look may read while the other robot is in flight.
    const MAXSUCC: usize = 4 * MAXCOLORS;

    /// a move that was overtaken: the robot lands short of where it aimed
    const M_MISS: u32 = 3;

    /// Effect of `END_MOVE` in `Robots.pml`, for a robot whose pending move `p`
    /// is not STAY.  Returns the new position and the other robot's new pending
    /// move.
    #[inline(always)]
    fn end_move(pos: u32, p: u32, op: u32) -> (u32, u32) {
        if pos == FAR {
            (NEAR, if op != M_STAY { M_MISS } else { op })
        } else {
            match p {
                M_MISS => (NEAR, if op != M_STAY { M_MISS } else { op }),
                M_OTHER => (SAME, if op != M_STAY && pos != SAME { M_MISS } else { op }),
                _ => (
                    pos,
                    match op {
                        M_HALF => M_OTHER,
                        M_STAY => M_STAY,
                        _ => M_MISS,
                    },
                ),
            }
        }
    }

    /// one fully synchronous round (deterministic)
    #[inline]
    fn fsync_round(a: &Algo, pos: u32, ca: u32, cb: u32) -> (u32, u32, u32) {
        let sp = pos == SAME;
        let (nca, mva) = a.get(sp, ca, cb);
        let (ncb, mvb) = a.get(sp, cb, ca);
        // both robots Look before either Computes, so both see the old colours
        let pa = if sp { M_STAY } else { mva };
        let mut pb = if sp { M_STAY } else { mvb };
        let mut pos = pos;
        if pa != M_STAY {
            let (np, npb) = end_move(pos, pa, pb);
            pos = np;
            pb = npb;
        }
        if pb != M_STAY {
            pos = end_move(pos, pb, M_STAY).0;
        }
        (pos, nca, ncb)
    }

    /// one round in which a single robot (the one with colour `cm`) acts
    #[inline]
    fn ssync_single(a: &Algo, pos: u32, cm: u32, co: u32) -> (u32, u32) {
        let sp = pos == SAME;
        let (nc, mv) = a.get(sp, cm, co);
        let p = if sp { M_STAY } else { mv };
        let pos = if p != M_STAY { end_move(pos, p, M_STAY).0 } else { pos };
        (pos, nc)
    }

    pub fn check_fsync(a: &Algo) -> bool {
        let n = a.n;
        let limit = 3 * n * n + 2;
        for pos0 in [SAME, NEAR, FAR] {
            for ca in 0..n {
                for cb in 0..n {
                    let (mut p, mut x, mut y) = (pos0, ca, cb);
                    let mut ok = false;
                    for _ in 0..limit {
                        if p == SAME {
                            ok = true;
                            break;
                        }
                        let r = fsync_round(a, p, x, y);
                        p = r.0;
                        x = r.1;
                        y = r.2;
                    }
                    if !ok {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn check_ssync(a: &Algo) -> bool {
        let n = a.n as usize;
        let ns = 3 * n * n;
        let enc = |p: u32, x: u32, y: u32| (p as usize * n + x as usize) * n + y as usize;
        let mut succ = vec![[(0usize, 0u8); 3]; ns];
        let mut nsucc = vec![0usize; ns];
        for p in 0..3u32 {
            for x in 0..n as u32 {
                for y in 0..n as u32 {
                    let s = enc(p, x, y);
                    if p == SAME {
                        continue; // GATHERED: terminal
                    }
                    let (p1, x1, y1) = fsync_round(a, p, x, y);
                    succ[s][0] = (enc(p1, x1, y1), 3);
                    let (p2, x2) = ssync_single(a, p, x, y);
                    succ[s][1] = (enc(p2, x2, y), 1);
                    let (p3, y3) = ssync_single(a, p, y, x);
                    succ[s][2] = (enc(p3, x, y3), 2);
                    nsucc[s] = 3;
                }
            }
        }
        let mut inits = Vec::new();
        for p in [SAME, NEAR, FAR] {
            for x in 0..n as u32 {
                for y in 0..n as u32 {
                    inits.push(enc(p, x, y));
                }
            }
        }
        !has_bad_scc(ns, &inits, |s| succ[s][..nsucc[s]].to_vec(), |_| true)
    }

    /// Tarjan search for an SCC holding an A-activation, a B-activation and a
    /// state satisfying `bad_state`.
    fn has_bad_scc<F, G>(nstates: usize, inits: &[usize], succ: F, bad_state: G) -> bool
    where
        F: Fn(usize) -> Vec<(usize, u8)>,
        G: Fn(usize) -> bool,
    {
        let mut index = vec![u32::MAX; nstates];
        let mut low = vec![0u32; nstates];
        let mut onstk = vec![false; nstates];
        let mut comp = vec![u32::MAX; nstates];
        let mut stack: Vec<usize> = Vec::new();
        let mut next_index = 0u32;
        let mut ncomp = 0u32;

        for &s0 in inits {
            if index[s0] != u32::MAX {
                continue;
            }
            let mut frames: Vec<(usize, Vec<(usize, u8)>, usize)> = Vec::new();
            index[s0] = next_index;
            low[s0] = next_index;
            next_index += 1;
            stack.push(s0);
            onstk[s0] = true;
            frames.push((s0, succ(s0), 0));
            while let Some(fr) = frames.last_mut() {
                let v = fr.0;
                if fr.2 < fr.1.len() {
                    let w = fr.1[fr.2].0;
                    fr.2 += 1;
                    if index[w] == u32::MAX {
                        index[w] = next_index;
                        low[w] = next_index;
                        next_index += 1;
                        stack.push(w);
                        onstk[w] = true;
                        frames.push((w, succ(w), 0));
                    } else if onstk[w] && index[w] < low[v] {
                        low[v] = index[w];
                    }
                } else {
                    frames.pop();
                    if let Some(pfr) = frames.last_mut() {
                        let pv = pfr.0;
                        if low[v] < low[pv] {
                            low[pv] = low[v];
                        }
                    }
                    if low[v] == index[v] {
                        let id = ncomp;
                        ncomp += 1;
                        let mut members = Vec::new();
                        loop {
                            let w = stack.pop().unwrap();
                            onstk[w] = false;
                            comp[w] = id;
                            members.push(w);
                            if w == v {
                                break;
                            }
                        }
                        let (mut a, mut b, mut bad) = (false, false, false);
                        for &m in &members {
                            bad |= bad_state(m);
                            for (w, lab) in succ(m) {
                                if comp[w] == id {
                                    a |= lab & 1 != 0;
                                    b |= lab & 2 != 0;
                                }
                            }
                        }
                        if a && b && bad {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Per-robot state, packed as `((phase * n + colour) * n + next_colour) * 4 + pending`.
    #[inline(always)]
    fn mk(n: u32, phase: u32, color: u32, ncol: u32, pend: u32) -> u32 {
        ((phase * n + color) * n + ncol) * 4 + pend
    }

    /// Re-usable working memory for checking many algorithms of the same model.
    pub struct Checker {
        n: u32,
        light: Light,
        /// offer BOTH rule tables to a Look while the other robot is in flight.
        /// See the long comment in `succs`: without it a PASS is not a proof
        /// for an algorithm whose two tables differ.
        flight_aware: bool,
        rmul: usize,
        gen: Vec<u32>,
        cur_gen: u32,
        index: Vec<u32>,
        low: Vec<u32>,
        onstk: Vec<bool>,
        comp: Vec<u64>,
        comp_counter: u64,
        stack: Vec<u32>,
        fr_v: Vec<u32>,
        fr_i: Vec<u8>,
        fr_s: Vec<[u32; MAXSUCC]>,
        fr_l: Vec<[u8; MAXSUCC]>,
        fr_n: Vec<u8>,
        members: Vec<u32>,
    }

    impl Checker {
        pub fn new(n: u32, light: Light) -> Self {
            Checker::with(n, light, true)
        }

        /// `flight_aware == false` is `src/bin/fast_check.rs` exactly as it
        /// stands, kept so the two can be run against each other and the
        /// difference counted rather than asserted.
        pub fn with(n: u32, light: Light, flight_aware: bool) -> Self {
            let rmul = (5 * n * n * 4) as usize;
            let nstates = 3 * rmul * rmul;
            Checker {
                n,
                light,
                flight_aware,
                rmul,
                gen: vec![0; nstates],
                cur_gen: 0,
                index: vec![0; nstates],
                low: vec![0; nstates],
                onstk: vec![false; nstates],
                comp: vec![u64::MAX; nstates],
                comp_counter: 0,
                stack: Vec::with_capacity(4096),
                fr_v: Vec::with_capacity(4096),
                fr_i: Vec::with_capacity(4096),
                fr_s: Vec::with_capacity(4096),
                fr_l: Vec::with_capacity(4096),
                fr_n: Vec::with_capacity(4096),
                members: Vec::with_capacity(4096),
            }
        }

        #[inline(always)]
        fn enc(&self, pos: u32, ra: u32, rb: u32) -> u32 {
            ((pos as usize * self.rmul + ra as usize) * self.rmul + rb as usize) as u32
        }
        #[inline(always)]
        fn dec(&self, s: u32) -> (u32, u32, u32) {
            let s = s as usize;
            (
                (s / self.rmul / self.rmul) as u32,
                (s / self.rmul % self.rmul) as u32,
                (s % self.rmul) as u32,
            )
        }
        #[inline(always)]
        fn phase(&self, r: u32) -> u32 {
            r / (self.n * self.n * 4)
        }
        #[inline(always)]
        fn color(&self, r: u32) -> u32 {
            (r / (self.n * 4)) % self.n
        }
        #[inline(always)]
        fn ncol(&self, r: u32) -> u32 {
            (r / 4) % self.n
        }
        #[inline(always)]
        fn pend(&self, r: u32) -> u32 {
            r % 4
        }

        /// Successors of `s`.  Label 1 = robot A was activated, 2 = robot B.
        ///
        /// This is also the only place `mod over` consults the algorithm, so it
        /// is where `coloc_slots` reads off which co-located rules the
        /// over-approximating model can reach.
        fn succs(
            &self,
            a: &Algo,
            s: u32,
            out_s: &mut [u32; MAXSUCC],
            out_l: &mut [u8; MAXSUCC],
            mut touched: Option<&mut u16>,
        ) -> usize {
            let (pos, ra, rb) = self.dec(s);
            if pos == SAME && self.pend(ra) == M_STAY && self.pend(rb) == M_STAY {
                return 0; // GATHERED: the Promela schedulers leave their loop
            }
            let mut k = 0usize;
            for actor in 0..2u32 {
                let (me, ot) = if actor == 0 { (ra, rb) } else { (rb, ra) };
                let lab: u8 = if actor == 0 { 1 } else { 2 };
                match self.phase(me) {
                    P_LOOK => {
                        let mycol = self.color(me);
                        let sp = pos == SAME;
                        let other_moving =
                            self.phase(ot) == P_EMOVE && self.pend(ot) != M_STAY;
                        let other_computing = self.phase(ot) == P_ECOMP;
                        let (oc, on) = (self.color(ot), self.ncol(ot));
                        let mut seen = [0u32; MAXCOLORS];
                        let nseen = if !other_computing {
                            seen[0] = oc;
                            1
                        } else {
                            match self.light {
                                Light::Atomic => {
                                    seen[0] = oc;
                                    1
                                }
                                Light::Regular => {
                                    seen[0] = oc;
                                    if on != oc {
                                        seen[1] = on;
                                        2
                                    } else {
                                        1
                                    }
                                }
                                Light::Safe => {
                                    for c in 0..self.n {
                                        seen[c as usize] = c;
                                    }
                                    self.n as usize
                                }
                            }
                        };
                        for &c in seen.iter().take(nseen) {
                            let (nc, mv) = a.get(sp, mycol, c);
                            if sp {
                                if let Some(t) = touched.as_mut() {
                                    **t |= 1u16 << (mycol * self.n + c);
                                }
                            }
                            let p = if sp && !other_moving {
                                M_STAY
                            } else if other_moving && (mv == M_HALF || mv == M_OTHER) {
                                M_MISS
                            } else {
                                mv
                            };
                            let me2 = mk(self.n, P_BCOMP, mycol, nc, p);
                            out_s[k] = if actor == 0 {
                                self.enc(pos, me2, ot)
                            } else {
                                self.enc(pos, ot, me2)
                            };
                            out_l[k] = lab;
                            k += 1;
                        }
                        // ---- the repair.
                        //
                        // `fast_check` decides which RULE TABLE a Look consults
                        // from the abstract distance between the robots' ACTUAL
                        // positions.  In the continuous model it is decided by
                        // the OBSERVED position, and Definition 2.4 lets a Look
                        // find a robot that is between its BeginMove and its
                        // EndMove at any point of the segment it is traversing
                        // -- including, in particular, the looker's own point.
                        // So while the other robot is in flight BOTH tables are
                        // reachable, whatever the distance between the actual
                        // positions, and the original consults only one of them.
                        //
                        // That is a hole in the over-approximation, not a
                        // conservatism: it REMOVES behaviours, so it can turn a
                        // fail into a PASS.  It is invisible for class-L
                        // algorithms, whose two tables are equal, which is why
                        // the seven three-colour solutions never showed it.  On
                        // distance-aware algorithms it is real, and
                        // `--selftest` carries the witness: `lasso_check`
                        // refutes
                        //   ...__O1_S0_O0_O0_O1_H1_S2_O2_O2_S1_O0_S0_S1_H2_S1_S1_O0_H0
                        // with a 60-event lasso that `scripts/check_certificate_n.py`
                        // validates from first principles, and the original
                        // `fast_check` reports PASS on it.  Its co-located Look
                        // observes the other robot at 3/4 while that robot is
                        // actually at 1/2, flying to 1.
                        //
                        // The fix OFFERS the other table as well, and adds the
                        // successors rather than replacing any, so the model
                        // here has strictly more behaviours than the original:
                        // a PASS of this checker is a PASS of that one, and the
                        // direction that matters is safe by construction.
                        //
                        // A Look that observes the other robot AT the looker's
                        // own position computes its destination from that point,
                        // so ToHalf and ToOther both land where the looker
                        // already is: the move is a Stay.
                        if self.flight_aware && other_moving {
                            for &c in seen.iter().take(nseen) {
                                let (nc, mv) = a.get(!sp, mycol, c);
                                if !sp {
                                    if let Some(t) = touched.as_mut() {
                                        **t |= 1u16 << (mycol * self.n + c);
                                    }
                                }
                                let p = if !sp {
                                    M_STAY
                                } else if mv == M_HALF || mv == M_OTHER {
                                    M_MISS
                                } else {
                                    mv
                                };
                                let me2 = mk(self.n, P_BCOMP, mycol, nc, p);
                                out_s[k] = if actor == 0 {
                                    self.enc(pos, me2, ot)
                                } else {
                                    self.enc(pos, ot, me2)
                                };
                                out_l[k] = lab;
                                k += 1;
                            }
                        }
                    }
                    other_phase => {
                        let (me2, ot2, npos) = match other_phase {
                            P_BCOMP => (
                                mk(self.n, P_ECOMP, self.color(me), self.ncol(me), self.pend(me)),
                                ot,
                                pos,
                            ),
                            P_ECOMP => {
                                let c = self.ncol(me);
                                (mk(self.n, P_BMOVE, c, c, self.pend(me)), ot, pos)
                            }
                            P_BMOVE => (
                                mk(self.n, P_EMOVE, self.color(me), self.ncol(me), self.pend(me)),
                                ot,
                                pos,
                            ),
                            _ => {
                                let p = self.pend(me);
                                let (npos, ot2) = if p != M_STAY {
                                    let (np, nop) = end_move(pos, p, self.pend(ot));
                                    (np, ot - (ot % 4) + nop)
                                } else {
                                    (pos, ot)
                                };
                                (
                                    mk(self.n, P_LOOK, self.color(me), self.ncol(me), M_STAY),
                                    ot2,
                                    npos,
                                )
                            }
                        };
                        out_s[k] = if actor == 0 {
                            self.enc(npos, me2, ot2)
                        } else {
                            self.enc(npos, ot2, me2)
                        };
                        out_l[k] = lab;
                        k += 1;
                    }
                }
            }
            k
        }

        fn init_states(&self, a: &Algo) -> Vec<u32> {
            let mut inits = Vec::new();
            for pos in [SAME, NEAR, FAR] {
                for ca in 0..a.n {
                    for cb in 0..a.n {
                        inits.push(self.enc(
                            pos,
                            mk(self.n, P_LOOK, ca, ca, M_STAY),
                            mk(self.n, P_LOOK, cb, cb, M_STAY),
                        ));
                    }
                }
            }
            inits
        }

        /// `true` if the algorithm solves rendezvous: no reachable strongly
        /// connected component holds an activation of each robot and a
        /// configuration that is not gathered.  This is the YES of the
        /// campaign, and it is a theorem about the algorithm.
        pub fn check(&mut self, a: &Algo) -> bool {
            self.cur_gen = self.cur_gen.wrapping_add(1);
            if self.cur_gen == 0 {
                self.gen.iter_mut().for_each(|g| *g = 0);
                self.cur_gen = 1;
            }
            let g = self.cur_gen;
            let mut next_index = 0u32;
            self.stack.clear();
            let mut sbuf = [0u32; MAXSUCC];
            let mut lbuf = [0u8; MAXSUCC];

            let inits = self.init_states(a);
            for &s0 in &inits {
                if self.gen[s0 as usize] == g {
                    continue;
                }
                self.gen[s0 as usize] = g;
                self.index[s0 as usize] = next_index;
                self.low[s0 as usize] = next_index;
                next_index += 1;
                self.stack.push(s0);
                self.onstk[s0 as usize] = true;
                self.fr_v.clear();
                self.fr_i.clear();
                self.fr_s.clear();
                self.fr_l.clear();
                self.fr_n.clear();
                let k = self.succs(a, s0, &mut sbuf, &mut lbuf, None);
                self.fr_v.push(s0);
                self.fr_i.push(0);
                self.fr_s.push(sbuf);
                self.fr_l.push(lbuf);
                self.fr_n.push(k as u8);

                while !self.fr_v.is_empty() {
                    let top = self.fr_v.len() - 1;
                    let v = self.fr_v[top];
                    if self.fr_i[top] < self.fr_n[top] {
                        let w = self.fr_s[top][self.fr_i[top] as usize];
                        self.fr_i[top] += 1;
                        if self.gen[w as usize] != g {
                            self.gen[w as usize] = g;
                            self.index[w as usize] = next_index;
                            self.low[w as usize] = next_index;
                            next_index += 1;
                            self.stack.push(w);
                            self.onstk[w as usize] = true;
                            let k = self.succs(a, w, &mut sbuf, &mut lbuf, None);
                            self.fr_v.push(w);
                            self.fr_i.push(0);
                            self.fr_s.push(sbuf);
                            self.fr_l.push(lbuf);
                            self.fr_n.push(k as u8);
                        } else if self.onstk[w as usize]
                            && self.index[w as usize] < self.low[v as usize]
                        {
                            self.low[v as usize] = self.index[w as usize];
                        }
                    } else {
                        self.fr_v.pop();
                        self.fr_i.pop();
                        self.fr_s.pop();
                        self.fr_l.pop();
                        self.fr_n.pop();
                        if let Some(&pv) = self.fr_v.last() {
                            if self.low[v as usize] < self.low[pv as usize] {
                                self.low[pv as usize] = self.low[v as usize];
                            }
                        }
                        if self.low[v as usize] == self.index[v as usize] {
                            let id = self.comp_counter;
                            self.comp_counter += 1;
                            self.members.clear();
                            loop {
                                let w = self.stack.pop().unwrap();
                                self.onstk[w as usize] = false;
                                self.comp[w as usize] = id;
                                self.members.push(w);
                                if w == v {
                                    break;
                                }
                            }
                            let (mut ea, mut eb, mut bad) = (false, false, false);
                            for i in 0..self.members.len() {
                                let m = self.members[i];
                                if self.dec(m).0 != SAME {
                                    bad = true;
                                }
                                let k = self.succs(a, m, &mut sbuf, &mut lbuf, None);
                                for j in 0..k {
                                    if self.comp[sbuf[j] as usize] == id {
                                        ea |= lbuf[j] & 1 != 0;
                                        eb |= lbuf[j] & 2 != 0;
                                    }
                                }
                            }
                            if ea && eb && bad {
                                return false;
                            }
                        }
                    }
                }
            }
            true
        }

        /// Which of the nine co-located rules this model can reach at all, as a
        /// bitmask of `me * n + other`.
        ///
        /// Only a diagnostic: it is printed by `verify` and used by
        /// `--selftest` to show that a YES really does depend on the co-located
        /// rules it is credited with, and nothing in the sweep's classification
        /// rests on it.
        pub fn coloc_slots(&mut self, a: &Algo) -> u16 {
            let mut touched = 0u16;
            let mut sbuf = [0u32; MAXSUCC];
            let mut lbuf = [0u8; MAXSUCC];
            let mut seen: std::collections::HashSet<u32> = Default::default();
            let mut q = std::collections::VecDeque::new();
            for s in self.init_states(a) {
                if seen.insert(s) {
                    q.push_back(s);
                }
            }
            while let Some(s) = q.pop_front() {
                let k = self.succs(a, s, &mut sbuf, &mut lbuf, Some(&mut touched));
                for j in 0..k {
                    if seen.insert(sbuf[j]) {
                        q.push_back(sbuf[j]);
                    }
                }
            }
            touched
        }
    }
}
// --------------------------------------------------------------- the cover
//
// Phase 1.  For one residue apart part there are 9^9 = 387 420 489 fillings of
// the nine co-located rules.  A refutation reads only the slots at which some
// Look of it observed the other robot at the looker's own position, so it is
// equally an execution of every filling that agrees with it there.  The sweep
// walks the 9^9 fillings, prunes a subtree the moment a collected pattern is
// fully satisfied on it, and runs the checkers only on what is left.

/// The nine co-located rules, as nine digits `mv * 3 + nc` — the same digit
/// order `Algo::from_digits` reads.
type Fill = [u8; 9];

/// A partial assignment of them.  `mask` names the slots a refutation read;
/// every filling agreeing with `val` on those slots is refuted by that same
/// refutation.  `mask == 0` is the whole space (an FSYNC or SSYNC refutation,
/// which consults no co-located rule at all); `mask == 0x1ff` is one point.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Pat {
    mask: u16,
    val: Fill,
}

impl Pat {
    #[inline]
    fn matches(&self, f: &Fill) -> bool {
        for s in 0..9 {
            if self.mask & (1 << s) != 0 && self.val[s] != f[s] {
                return false;
            }
        }
        true
    }
    /// how many of the 9^9 fillings this one pattern covers
    fn weight(&self) -> u64 {
        9u64.pow(9 - (self.mask.count_ones()))
    }
    fn show(&self) -> String {
        let mut s = String::new();
        for i in 0..9 {
            if self.mask & (1 << i) != 0 {
                s.push((b'0' + self.val[i]) as char);
            } else {
                s.push('.');
            }
        }
        s
    }
    fn parse(s: &str) -> Option<Pat> {
        let b = s.as_bytes();
        if b.len() != 9 {
            return None;
        }
        let mut p = Pat { mask: 0, val: [0; 9] };
        for i in 0..9 {
            if b[i] == b'.' {
                continue;
            }
            if !(b'0'..=b'8').contains(&b[i]) {
                return None;
            }
            p.mask |= 1 << i;
            p.val[i] = b[i] - b'0';
        }
        Some(p)
    }
}

/// The collected patterns of one apart part, with the bitsets the walk prunes
/// on.
///
/// `bit[s][v]` holds one bit per pattern, set when that pattern is CONSISTENT
/// with slot `s` taking value `v` — either because it leaves `s` free or
/// because it fixes it to `v`.  The AND of those nine words over a complete
/// filling is non-zero exactly when some pattern matches it, and the AND over
/// the first `d` slots of `order`, intersected with `done[d]` (the patterns all
/// of whose slots lie in that prefix), is non-zero exactly when some pattern
/// already covers the whole subtree.  So the walk prunes at the shallowest
/// depth at which that is true, and `order` is chosen per apart part to make
/// that depth small.
struct Cover {
    pats: Vec<Pat>,
    order: [u8; 9],
    words: usize,
    /// flat `[(slot * 9 + value) * words + w]`
    bit: Vec<u64>,
    /// `done[d]`, `d` in `0..=9`, flat `[d * words + w]`
    done: Vec<u64>,
    /// bumped on every push, so a walk in progress knows to rebuild its stack
    version: u64,
}

impl Cover {
    fn new(order: [u8; 9]) -> Cover {
        Cover { pats: Vec::new(), order, words: 0, bit: Vec::new(), done: Vec::new(), version: 0 }
    }

    fn rebuild(&mut self) {
        let words = (self.pats.len() + 63) / 64;
        self.words = words;
        self.bit = vec![0u64; 81 * words];
        self.done = vec![0u64; 10 * words];
        // where each slot sits in the walk order
        let mut depth_of = [0usize; 9];
        for d in 0..9 {
            depth_of[self.order[d] as usize] = d;
        }
        for (i, p) in self.pats.iter().enumerate() {
            let (w, b) = (i / 64, 1u64 << (i % 64));
            for s in 0..9usize {
                if p.mask & (1 << s) == 0 {
                    for v in 0..9usize {
                        self.bit[(s * 9 + v) * words + w] |= b;
                    }
                } else {
                    self.bit[(s * 9 + p.val[s] as usize) * words + w] |= b;
                }
            }
            // the shallowest depth by which every slot of `p` has been assigned
            let mut deepest = 0usize;
            for s in 0..9usize {
                if p.mask & (1 << s) != 0 {
                    deepest = deepest.max(depth_of[s] + 1);
                }
            }
            for d in deepest..=9 {
                self.done[d * words + w] |= b;
            }
        }
    }

    fn push(&mut self, p: Pat) {
        self.pats.push(p);
        self.version += 1;
        self.rebuild();
    }

    fn covered(&self, f: &Fill) -> bool {
        if self.words == 0 {
            return false;
        }
        for w in 0..self.words {
            let mut acc = u64::MAX;
            for s in 0..9usize {
                acc &= self.bit[(s * 9 + f[s] as usize) * self.words + w];
                if acc == 0 {
                    break;
                }
            }
            if acc != 0 {
                return true;
            }
        }
        false
    }

}

/// Everything one apart part contributes.  `covered + tested == 9^9` and
/// `covered + no + yes + und == 9^9` are both asserted before the record is
/// written.
#[derive(Default, Clone, Copy)]
struct ApartCounts {
    /// fillings never handed to a checker, because a pattern covered them
    covered: u64,
    /// fillings a checker actually ran on
    tested: u64,
    no: u64,
    yes: u64,
    und_exh: u64,
    und_rexh: u64,
    und_trunc: u64,
    und_cap: u64,
    /// patterns collected
    pats: u64,
    /// refutations for which no replayable lasso could be extracted, so the
    /// filling is NO but contributes no pattern
    no_nopattern: u64,
    /// undecided fillings that a LATER pattern turned out to cover, and which
    /// `settle` therefore re-classified NO
    settled: u64,
    /// YES fillings additionally put through the lasso search, which must come
    /// back UNKNOWN
    crosschecked: u64,
    /// nodes of the 9-slot tree the walk visited
    visits: u64,
    /// covered-tests performed (one per visited node)
    covertests: u64,
    /// microseconds spent in `decide`, in `fast_check` and in witness extraction
    us_decide: u64,
    us_fast: u64,
    us_witness: u64,
    us_total: u64,
    /// covered algorithms whose borrowed certificate was rebuilt and replayed
    /// against them, and how many of those replays disagreed.  Carried here,
    /// and not only in the results record, so that the summary reports the
    /// control from the same place as the verdicts it sits beside.
    audit_ok: u64,
    audit_fail: u64,
}

impl ApartCounts {
    fn und(&self) -> u64 {
        self.und_exh + self.und_rexh + self.und_trunc + self.und_cap
    }
    /// undecided because the checker LOOKED and found nothing, as against
    /// undecided because it was cut off
    fn und_looked(&self) -> u64 {
        self.und_exh
    }
    fn und_cutoff(&self) -> u64 {
        self.und_trunc + self.und_cap
    }
    fn add(&mut self, o: &ApartCounts) {
        self.covered += o.covered;
        self.tested += o.tested;
        self.no += o.no;
        self.yes += o.yes;
        self.und_exh += o.und_exh;
        self.und_rexh += o.und_rexh;
        self.und_trunc += o.und_trunc;
        self.und_cap += o.und_cap;
        self.pats += o.pats;
        self.no_nopattern += o.no_nopattern;
        self.settled += o.settled;
        self.crosschecked += o.crosschecked;
        self.visits += o.visits;
        self.covertests += o.covertests;
        self.us_decide += o.us_decide;
        self.us_fast += o.us_fast;
        self.us_witness += o.us_witness;
        self.us_total += o.us_total;
        self.audit_ok += o.audit_ok;
        self.audit_fail += o.audit_fail;
    }
    fn fields(&self) -> [u64; 20] {
        [
            self.covered, self.tested, self.no, self.yes, self.und_exh, self.und_rexh,
            self.und_trunc, self.und_cap, self.pats, self.no_nopattern, self.settled,
            self.visits, self.covertests, self.us_decide, self.us_fast, self.us_witness,
            self.us_total, self.crosschecked, self.audit_ok, self.audit_fail,
        ]
    }
    fn from_fields(f: &[u64]) -> ApartCounts {
        ApartCounts {
            covered: f[0], tested: f[1], no: f[2], yes: f[3], und_exh: f[4], und_rexh: f[5],
            und_trunc: f[6], und_cap: f[7], pats: f[8], no_nopattern: f[9], settled: f[10],
            visits: f[11], covertests: f[12], us_decide: f[13], us_fast: f[14],
            us_witness: f[15], us_total: f[16], crosschecked: f[17],
            audit_ok: f[18], audit_fail: f[19],
        }
    }
    /// Every filling of this apart part, in exactly one class.
    ///
    /// `no` counts only the fillings a checker ran on AND refuted.  A COVERED
    /// filling is NO too -- that is the whole point of the covering mechanism --
    /// but it never reaches `leaf()`, so it is counted in `covered` and in
    /// nothing else.  The total NO is therefore `covered + no`, and the
    /// partition is
    ///
    /// ```text
    ///     covered + tested                 == 9^9        (the walk)
    ///     covered + no + yes + und         == 9^9        (the verdicts)
    /// ```
    ///
    /// The second identity was written `no + yes + und == 9^9`, which holds
    /// only when the cover is empty.  Nothing exercised it: `selftest` never
    /// calls `sweep_apart`, and `probe` runs under `--max-leaves`, which leaves
    /// the apart part INCOMPLETE and skips this check.  So the FIRST apart part
    /// ever swept to the end panicked here, after the whole walk, inside the
    /// scoped worker -- losing the record (it is written only after
    /// `sweep_apart` returns) and aborting the shard.
    fn check(&self, what: &str) {
        let total = 9u64.pow(9);
        assert_eq!(
            self.covered + self.tested,
            total,
            "{}: the walk did not visit every filling exactly once",
            what
        );
        assert_eq!(
            self.covered + self.no + self.yes + self.und(),
            total,
            "{}: YES, NO and UNDECIDED do not partition the fillings",
            what
        );
    }
}

// ------------------------------------------------------------ building algos

/// The nine apart rules of a class-L code string, as digits.
fn apart_of(code: &str, n: u32) -> Option<Fill> {
    let a = Algo::parse(n, true, code).ok()?;
    let mut f = [0u8; 9];
    for me in 0..n {
        for ot in 0..n {
            let (nc, mv) = a.get(true, me, ot);
            f[(me * n + ot) as usize] = (mv * n + nc) as u8;
        }
    }
    Some(f)
}

/// The distance-aware algorithm with these apart rules and this filling of the
/// co-located ones.  The digit order is the one `Algo::idx` uses: the nine
/// co-located rules first, as the `..s` guards of a code string.
fn algo_of(apart: &Fill, fill: &Fill, n: u32) -> Algo {
    let mut digits = [0u32; 18];
    for s in 0..9 {
        digits[s] = fill[s] as u32;
        digits[9 + s] = apart[s] as u32;
    }
    Algo::from_digits(n, false, &digits)
}

/// The filling a distance-aware algorithm carries, the inverse of `algo_of`.
fn fill_of(a: &Algo) -> Fill {
    let n = a.n;
    let mut f = [0u8; 9];
    for me in 0..n {
        for ot in 0..n {
            let (nc, mv) = a.get(true, me, ot);
            f[(me * n + ot) as usize] = (mv * n + nc) as u8;
        }
    }
    f
}

// ------------------------------------------------- the independent re-replay

/// The result of replaying a certificate from its event list alone.
struct Replay {
    obs: Vec<(i128, i128)>,
    /// the co-located rules the replay consulted
    coloc: u16,
    /// loop closes up to a non-degenerate affine map of the line (Lemma L1/L2)
    closes: bool,
    /// each robot completes at least one cycle on the loop
    fair: bool,
}

/// Replay a lasso certificate against an algorithm, in exact rationals, from
/// the event list and nothing else.
///
/// This is deliberately a second implementation and not a call into `witness`:
/// `witness` derives the events from the graph it just built, so it cannot
/// disagree with itself.  Here the events are data — robot, phase, observed
/// colour, flight sample — and everything else is recomputed, which is what
/// makes it usable for the job the covering mechanism needs: replaying ONE
/// certificate against ANOTHER algorithm.
///
/// It returns `None` the moment anything is not a legal execution: a phase out
/// of turn, a colour the other light cannot show, a position the other robot is
/// not at, or a configuration that is gathered.  The caller treats `None` as
/// "this certificate does not refute this algorithm", never as an error to work
/// around.
fn replay_cert(a: &Algo, c: &Cert, light: Light) -> Option<Replay> {
    let n = a.n;
    let rq0 = |p: i128, col: u32| RQ {
        pos: Q::int(p),
        dest: Q::int(p),
        land: Q::int(p),
        col,
        ncol: col,
        ph: PH_LOOK,
    };
    let mut rq = [rq0(c.init[0].0, c.init[0].1), rq0(c.init[1].0, c.init[1].1)];
    if c.init[0].1 >= n || c.init[1].1 >= n {
        return None;
    }
    let pending = |r: &RQ| -> Option<Q> {
        match r.ph {
            PH_LOOK => None,
            PH_EM => Some(r.land),
            _ => Some(r.dest),
        }
    };
    let gathered = |rq: &[RQ; 2]| -> bool {
        if rq[0].pos != rq[1].pos {
            return false;
        }
        let p = rq[0].pos;
        for i in 0..2 {
            if let Some(d) = pending(&rq[i]) {
                if d != p {
                    return false;
                }
            }
        }
        true
    };
    if gathered(&rq) {
        return None;
    }
    let mut obs = Vec::new();
    let mut coloc = 0u16;
    let step = |rq: &mut [RQ; 2], e: &Ev, obs: &mut Vec<(i128, i128)>, coloc: &mut u16| -> bool {
        let i = e.robot as usize;
        if i > 1 || e.kind != rq[i].ph {
            return false; // the robot is not due to perform that event
        }
        let o = 1 - i;
        match e.kind {
            PH_LOOK => {
                // Definition 2.4: the other robot's position, or -- between its
                // BeginMove and its EndMove -- a point of the segment it is
                // traversing, of which this model offers the seven SAMPLES.
                let in_flight = rq[o].ph == PH_EM && rq[o].land != rq[o].pos;
                let si = e.sample as usize;
                if si >= SAMPLES.len() || (!in_flight && si != 0) {
                    return false;
                }
                let k = SAMPLES[si] as i128;
                let p = rq[o].pos.mul(Q::new(12 - k, 12)).add(rq[o].land.mul(Q::new(k, 12)));
                // Definition 2.3: the colours that light can show
                let sc = e.seen_col as u32;
                if sc >= n {
                    return false;
                }
                let in_window = rq[o].ph == PH_EW && rq[o].ncol != rq[o].col;
                let readable = if !in_window {
                    sc == rq[o].col
                } else {
                    match light {
                        Light::Atomic => sc == rq[o].col,
                        Light::Regular => sc == rq[o].col || sc == rq[o].ncol,
                        Light::Safe => true,
                    }
                };
                if !readable {
                    return false;
                }
                obs.push((p.n, p.d));
                let same = p == rq[i].pos;
                if same {
                    *coloc |= 1u16 << (rq[i].col * n + sc);
                }
                let (nc, mv) = a.get(same, rq[i].col, sc);
                rq[i].ncol = nc;
                rq[i].dest = match mv {
                    M_STAY => rq[i].pos,
                    M_HALF => rq[i].pos.add(p).mul(Q::new(1, 2)),
                    _ => p,
                };
                rq[i].ph = PH_BW;
            }
            PH_BW => rq[i].ph = PH_EW,
            PH_EW => {
                rq[i].col = rq[i].ncol;
                rq[i].ph = PH_BM;
            }
            PH_BM => {
                rq[i].land = rq[i].dest; // rigid motion: the move completes
                rq[i].ph = PH_EM;
            }
            _ => {
                rq[i].pos = rq[i].land;
                rq[i].dest = rq[i].land;
                rq[i].ph = PH_LOOK;
            }
        }
        true
    };
    for e in c.prefix.iter() {
        if !step(&mut rq, e, &mut obs, &mut coloc) || gathered(&rq) {
            return None;
        }
    }
    let head = rq;
    let mut moves = [0u32; 2];
    for e in c.loopv.iter() {
        if !step(&mut rq, e, &mut obs, &mut coloc) || gathered(&rq) {
            return None;
        }
        if e.kind == PH_EM {
            moves[e.robot as usize] += 1;
        }
    }
    // Lemma L2's hypotheses: the loop closes up to z -> alpha z + beta with
    // alpha != 0, and each robot completes a cycle on it.
    let closes = affine_closes(&head, &rq);
    let fair = moves[0] >= 1 && moves[1] >= 1;
    Some(Replay { obs, coloc, closes, fair })
}

/// Is `b` the image of `a` under some `z -> alpha z + beta` with `alpha != 0`,
/// the two configurations having the same discrete part?
fn affine_closes(a: &[RQ; 2], b: &[RQ; 2]) -> bool {
    for i in 0..2 {
        if a[i].col != b[i].col || a[i].ncol != b[i].ncol || a[i].ph != b[i].ph {
            return false;
        }
    }
    let xs = [a[0].pos, a[0].dest, a[0].land, a[1].pos, a[1].dest, a[1].land];
    let ys = [b[0].pos, b[0].dest, b[0].land, b[1].pos, b[1].dest, b[1].land];
    let piv = match (0..6).find(|&i| xs[i] != xs[0]) {
        Some(i) => i,
        None => return false, // a degenerate configuration pins nothing
    };
    // alpha = (ys[piv] - ys[0]) / (xs[piv] - xs[0])
    let dy = ys[piv].add(ys[0].mul(Q::int(-1)));
    let dx = xs[piv].add(xs[0].mul(Q::int(-1)));
    if dy.n == 0 {
        return false; // alpha == 0 collapses the line
    }
    let alpha = Q::new(dy.n * dx.d, dy.d * dx.n);
    let beta = ys[0].add(alpha.mul(xs[0]).mul(Q::int(-1)));
    for i in 0..6 {
        if ys[i] != alpha.mul(xs[i]).add(beta) {
            return false;
        }
    }
    true
}

/// The pattern a refutation licenses, or `None` when no replayable lasso came
/// out.
///
/// Every step is a gate, and failing one costs a pattern and never a verdict:
///
/// * an FSYNC or SSYNC refutation consults no co-located rule at all -- both
///   read `a.get(false, ..)` and nothing else, which `--selftest` checks by
///   re-filling the co-located rules at random and requiring the verdict not to
///   move -- so its pattern is the empty mask, covering all 9^9;
/// * otherwise the lasso is extracted and then REPLAYED from its event list by
///   `replay_cert`, and the pattern is accepted only if that replay reproduces
///   the observations rational for rational, finds the same co-located slots,
///   closes up to an affine map and is fair.
fn pattern_of(a: &Algo, o: &Opts, n: u32, out: &Outcome, cert: &mut Option<Cert>) -> Option<Pat> {
    if out.stage == Stage::Fsync || out.stage == Stage::Ssync {
        return Some(Pat { mask: 0, val: [0; 9] });
    }
    let c = witness_escalating(a, o, n, out)?;
    let r = replay_cert(a, &c, o.light)?;
    if r.obs != c.obs || r.coloc != c.coloc || !r.closes || !r.fair {
        return None;
    }
    let fill = fill_of(a);
    let p = Pat { mask: c.coloc, val: fill };
    *cert = Some(c);
    Some(p)
}
// ------------------------------------------------------- the per-apart sweep

/// A deterministic 64-bit stream, so the seeding pass and the audit draw the
/// same fillings on every machine and after every resume.  SplitMix64.
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA076_1D64_78BD_642F)
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn fill(&mut self) -> Fill {
        let mut f = [0u8; 9];
        for s in 0..9 {
            f[s] = (self.next() % 9) as u8;
        }
        f
    }
}

/// Everything one apart part produced.  Written as one record, under one lock,
/// so a shard that is killed resumes at an apart-part boundary and never in the
/// middle of one.
struct ApartOut {
    idx: usize,
    code: String,
    order: [u8; 9],
    counts: ApartCounts,
    pats: Vec<Pat>,
    yes: Vec<Fill>,
    und: Vec<(Fill, Mark)>,
    certs: Vec<(&'static str, String)>,
    audit_ok: u64,
    audit_fail: u64,
    audit_inside_broken: u64,
    audit_inside_tried: u64,
    /// false when `--max-leaves` stopped the walk: the apart part is NOT
    /// classified and the record says so rather than quietly reporting totals
    /// that do not add up
    complete: bool,
}

struct Walker<'a> {
    apart: Fill,
    n: u32,
    o: &'a Opts,
    sr: &'a mut Search,
    ck: &'a mut over::Checker,
    cover: Cover,
    out: ApartOut,
    /// `acc[d]` = AND of the bitsets of the first `d` slots of the walk order
    acc: Vec<Vec<u64>>,
    f: Fill,
    rng: Rng,
    leaf_cap: u64,
    stopped: bool,
    cert_every: u64,
    cover_audit: u64,
    max_out: usize,
    yes_crosscheck: u64,
    capped_out: bool,
    /// heartbeat: interval, last emission, and when this apart part started
    hb_every: Duration,
    hb: Instant,
    t_start: Instant,
}

impl<'a> Walker<'a> {
    /// A line every `--heartbeat` seconds while one apart part is in progress.
    ///
    /// The per-apart-part line in `run_sweep` is the real progress report, but
    /// at the measured rate one apart part is of the order of a DAY, and an
    /// operator watching an unattended run has no way to tell a worker that is
    /// working from one that is wedged.  So each worker says where it is, and
    /// says it with the same split the summary uses -- UND(looked) is the
    /// checker having looked, CUTOFF is the budget having run out, and they are
    /// never added together.
    ///
    /// `walked` is how far through the 9^9 fillings the walk has got, counting
    /// the ones it pruned, so the percentage is of the space and not of the
    /// leaves.
    fn heartbeat(&mut self) {
        if self.hb_every.is_zero() || self.hb.elapsed() < self.hb_every {
            return;
        }
        self.hb = Instant::now();
        let c = &self.out.counts;
        let walked = c.covered + c.tested;
        println!(
            "    .. apart {} {:.2}% of 9^9 | tested {} covered {} | NO {} YES {} \
             UND(looked) {} CUTOFF {} | pats {} | {:.0}s",
            self.out.idx,
            100.0 * walked as f64 / 9f64.powi(9),
            c.tested,
            c.covered,
            c.no,
            c.yes,
            c.und_looked(),
            c.und_cutoff(),
            c.pats,
            self.t_start.elapsed().as_secs_f64()
        );
        std::io::stdout().flush().ok();
    }

    fn rebuild_acc(&mut self) {
        let w = self.cover.words;
        for d in 0..=9 {
            if self.acc[d].len() != w {
                self.acc[d] = vec![0u64; w];
            }
        }
        for x in self.acc[0].iter_mut() {
            *x = u64::MAX;
        }
        for d in 0..9 {
            let s = self.cover.order[d] as usize;
            let v = self.f[s] as usize;
            for k in 0..w {
                self.acc[d + 1][k] = self.acc[d][k] & self.cover.bit[(s * 9 + v) * w + k];
            }
        }
    }

    /// Is the whole subtree below depth `d` covered?  True exactly when some
    /// pattern all of whose slots lie in the first `d` of the walk order
    /// already matches the prefix.
    fn pruned(&mut self, d: usize) -> bool {
        self.out.counts.covertests += 1;
        let w = self.cover.words;
        for k in 0..w {
            if self.acc[d][k] & self.cover.done[d * w + k] != 0 {
                return true;
            }
        }
        false
    }

    fn go(&mut self, d: usize) {
        if self.stopped {
            return;
        }
        self.out.counts.visits += 1;
        if self.pruned(d) {
            self.out.counts.covered += 9u64.pow(9 - d as u32);
            return;
        }
        if d == 9 {
            self.leaf();
            return;
        }
        let s = self.cover.order[d] as usize;
        for v in 0..9u8 {
            self.f[s] = v;
            let w = self.cover.words;
            if self.acc[d + 1].len() != w {
                self.acc[d + 1] = vec![0u64; w];
            }
            for k in 0..w {
                self.acc[d + 1][k] = self.acc[d][k] & self.cover.bit[(s * 9 + v as usize) * w + k];
            }
            self.go(d + 1);
            if self.stopped {
                return;
            }
        }
    }

    /// Classify one filling.
    ///
    /// **The over-approximating checker runs first.**  Measured on the residue
    /// (`census`), `fast_check` costs 0.18 ms on a filling nothing covers while
    /// exhausting the lasso search's graph on the same filling costs 34 ms, and
    /// a bit over half of those fillings are ones `fast_check` certifies.
    /// Deciding them with the cheap checker first is therefore worth about 2x
    /// on the whole campaign.
    ///
    /// It costs nothing in strength and nothing in soundness.  A `fast_check`
    /// PASS is a proof that the algorithm solves rendezvous, so no lasso search
    /// could have refuted it -- if one did, one of the two checkers would be
    /// unsound, and that is a thing to detect rather than to rely on.  So it IS
    /// detected: every YES is tested against the final cover by `settle`, which
    /// is complete and free, and one YES in `--yes-crosscheck` is additionally
    /// put through the lasso search in full and required to come back UNKNOWN.
    fn leaf(&mut self) {
        self.out.counts.tested += 1;
        if self.out.counts.tested > self.leaf_cap {
            self.stopped = true;
            self.out.complete = false;
            return;
        }
        self.heartbeat();
        let a = algo_of(&self.apart, &self.f, self.n);
        let t = Instant::now();
        let certified = self.ck.check(&a);
        self.out.counts.us_fast += t.elapsed().as_micros() as u64;
        if certified {
            self.out.counts.yes += 1;
            if self.out.yes.len() < self.max_out {
                self.out.yes.push(self.f);
            } else {
                self.capped_out = true;
            }
            if self.yes_crosscheck > 0 && self.out.counts.yes % self.yes_crosscheck == 1 {
                let t = Instant::now();
                let out = decide(self.sr, &a, self.o);
                self.out.counts.us_decide += t.elapsed().as_micros() as u64;
                self.out.counts.crosschecked += 1;
                if out.verdict == Verdict::Livelock {
                    panic!(
                        "{}",
                        format!(
                            "CONTRADICTION: fast_check certifies {} and lasso_check refutes                              it.  One of the two checkers is unsound; stopping rather than                              reporting either answer.",
                            a.code()
                        )
                    );
                }
            }
            return;
        }
        let t = Instant::now();
        let out = decide(self.sr, &a, self.o);
        self.out.counts.us_decide += t.elapsed().as_micros() as u64;
        match out.verdict {
            Verdict::Livelock => {
                self.out.counts.no += 1;
                let t = Instant::now();
                let mut cert: Option<Cert> = None;
                let p = pattern_of(&a, self.o, self.n, &out, &mut cert);
                self.out.counts.us_witness += t.elapsed().as_micros() as u64;
                match p {
                    Some(p) => {
                        self.out.counts.pats += 1;
                        if self.out.pats.len() < self.max_out {
                            self.out.pats.push(p);
                        } else {
                            self.capped_out = true;
                        }
                        if let Some(c) = cert.as_ref() {
                            self.audit(&p, c);
                            // `(pats - 1) % k == 0`, not `pats % k == 1`:
                            // with k = 1 the latter is never true, so
                            // `--cert-every 1` -- the setting an operator
                            // reaches for to get the most external validation
                            // possible -- silently produced NO certificates at
                            // all.  Both agree for every k > 1.
                            if self.cert_every > 0
                                && (self.out.counts.pats - 1) % self.cert_every == 0
                                && self.out.certs.len() < self.max_out
                            {
                                self.emit_certs(&p, c);
                            }
                        }
                        self.cover.push(p);
                        self.rebuild_acc();
                    }
                    None => {
                        // a refutation nobody can replay: the verdict stands,
                        // the pattern does not, and the filling is counted as
                        // one checker run that bought no coverage
                        self.out.counts.no_nopattern += 1;
                    }
                }
            }
            Verdict::Unknown => {
                // neither checker could decide it.  Which of the four ways the
                // search ended is recorded on the filling itself, because
                // "the checker looked at the whole graph" and "the budget ran
                // out" are not the same statement and must not be summed.
                match out.mark {
                    Mark::Exh => self.out.counts.und_exh += 1,
                    Mark::RExh => self.out.counts.und_rexh += 1,
                    Mark::Trunc => self.out.counts.und_trunc += 1,
                    Mark::Cap => self.out.counts.und_cap += 1,
                }
                if self.out.und.len() < self.max_out {
                    self.out.und.push((self.f, out.mark));
                } else {
                    self.capped_out = true;
                }
            }
        }
    }

    /// The control the covering mechanism lives or dies by.
    ///
    /// Take fillings that agree with the pattern on the slots its refutation
    /// read and differ from it everywhere else, build the ACTUAL algorithm each
    /// one denotes, and replay the borrowed certificate against it.  If the
    /// extraction under-reported a slot, the replay reads a rule it was not
    /// supposed to read, the trajectory moves, and the observations stop
    /// matching -- which is the failure this detects, one covered algorithm at
    /// a time, rather than assuming it cannot happen.
    fn audit(&mut self, p: &Pat, c: &Cert) {
        for _ in 0..self.cover_audit {
            let mut g = self.rng.fill();
            for s in 0..9 {
                if p.mask & (1 << s) != 0 {
                    g[s] = p.val[s];
                }
            }
            if g == self.f {
                continue;
            }
            let a2 = algo_of(&self.apart, &g, self.n);
            match replay_cert(&a2, c, self.o.light) {
                Some(r) if r.obs == c.obs && r.coloc == c.coloc && r.closes && r.fair => {
                    self.out.audit_ok += 1
                }
                _ => self.out.audit_fail += 1,
            }
        }
        // the other half of the control: a pattern that constrains nothing
        // would pass the above vacuously, so check that changing a slot the
        // refutation DID read can break the replay
        if p.mask != 0 && p.mask != 0x1ff {
            let s = (0..9).find(|i| p.mask & (1 << i) != 0).unwrap();
            let mut g = self.f;
            g[s] = (g[s] + 1) % 9;
            let a2 = algo_of(&self.apart, &g, self.n);
            self.out.audit_inside_tried += 1;
            match replay_cert(&a2, c, self.o.light) {
                Some(r) if r.obs == c.obs && r.coloc == c.coloc && r.closes && r.fair => {}
                _ => self.out.audit_inside_broken += 1,
            }
        }
    }

    fn emit_certs(&mut self, p: &Pat, c: &Cert) {
        let a = algo_of(&self.apart, &self.f, self.n);
        self.out.certs.push(("own", cert_json(&a, c)));
        // and one algorithm this program reports NO for WITHOUT running a
        // checker on it, so that the external validator sees the claim that
        // actually needs checking
        let mut g = self.rng.fill();
        for s in 0..9 {
            if p.mask & (1 << s) != 0 {
                g[s] = p.val[s];
            }
        }
        if g != self.f {
            let a2 = algo_of(&self.apart, &g, self.n);
            if let Some(r) = replay_cert(&a2, c, self.o.light) {
                if r.obs == c.obs && r.coloc == c.coloc && r.closes && r.fair {
                    self.out.certs.push(("covered", cert_json(&a2, c)));
                }
            }
        }
    }
}

/// Sweep one residue apart part: every filling of its nine co-located rules,
/// classified YES, NO or UNDECIDED.
fn sweep_apart(
    idx: usize,
    code: &str,
    o: &Opts,
    n: u32,
    sr: &mut Search,
    ck: &mut over::Checker,
    cfg: &SweepCfg,
) -> ApartOut {
    let t_all = Instant::now();
    let apart = apart_of(code, n)
        .unwrap_or_else(|| panic!("{}", format!("apart part {idx} is not a class-L code: {code}")));

    // ---- seeding.  Patterns from a deterministic sample, both to start the
    // cover off and to choose the walk order: the walk prunes at the shallowest
    // depth by which a pattern's slots have all been assigned, so the slots
    // refutations actually read belong at the front.  A different order changes
    // only how long the walk takes, never what it decides.
    let mut rng = Rng::new(0x_C0_17E_u64.wrapping_mul(idx as u64 + 1));
    let mut seeds: Vec<(Pat, Option<Cert>)> = Vec::new();
    let mut freq = [0u32; 9];
    for _ in 0..cfg.seed_fillings {
        let f = rng.fill();
        let a = algo_of(&apart, &f, n);
        if ck.check(&a) {
            continue; // YES: no refutation to extract a pattern from
        }
        let out = decide(sr, &a, o);
        if out.verdict != Verdict::Livelock {
            continue;
        }
        let mut cert = None;
        if let Some(p) = pattern_of(&a, o, n, &out, &mut cert) {
            for s in 0..9 {
                if p.mask & (1 << s) != 0 {
                    freq[s] += 1;
                }
            }
            seeds.push((p, cert));
        }
    }
    let mut ord: Vec<u8> = (0..9u8).collect();
    ord.sort_by_key(|&s| (std::cmp::Reverse(freq[s as usize]), s));
    let mut order = [0u8; 9];
    order.copy_from_slice(&ord);

    let mut w = Walker {
        apart,
        n,
        o,
        sr,
        ck,
        cover: Cover::new(order),
        out: ApartOut {
            idx,
            code: code.to_string(),
            order,
            counts: ApartCounts::default(),
            pats: Vec::new(),
            yes: Vec::new(),
            und: Vec::new(),
            certs: Vec::new(),
            audit_ok: 0,
            audit_fail: 0,
            audit_inside_broken: 0,
            audit_inside_tried: 0,
            complete: true,
        },
        acc: (0..=9).map(|_| Vec::new()).collect(),
        f: [0u8; 9],
        rng: Rng::new(0x5EED_u64.wrapping_mul(idx as u64 + 7)),
        leaf_cap: cfg.max_leaves,
        stopped: false,
        cert_every: cfg.cert_every,
        cover_audit: cfg.cover_audit,
        max_out: cfg.max_out,
        yes_crosscheck: cfg.yes_crosscheck,
        capped_out: false,
        hb_every: cfg.heartbeat,
        hb: Instant::now(),
        t_start: t_all,
    };
    // The seed patterns are refutations like any other and go straight in; the
    // fillings they came from are NOT counted as tested, because the walk will
    // reach each of them again and either prune it (the usual case, since a
    // pattern covers its own filling) or test it.
    for (p, _) in seeds.iter() {
        w.cover.push(*p);
        w.out.counts.pats += 1;
        if w.out.pats.len() < w.max_out {
            w.out.pats.push(*p);
        }
    }
    for (p, c) in seeds.iter() {
        if let Some(c) = c.as_ref() {
            // the seed fillings are not in `w.f`, so audit against the
            // pattern's own values, which is what the cover will use
            let saved = w.f;
            w.f = p.val;
            w.audit(p, c);
            w.f = saved;
        }
    }
    w.rebuild_acc();
    w.go(0);

    // ---- settle.  A filling tested early can be covered by a pattern found
    // later: the borrowed refutation is an execution of it, so it is NO, and
    // the checker simply had not seen that lasso at the budget it ran at.  An
    // undecided that the final cover reaches is therefore re-classified; a YES
    // that it reaches is a contradiction between the two checkers and stops the
    // run, because one of them would then be unsound.
    let mut kept: Vec<(Fill, Mark)> = Vec::new();
    for (f, m) in w.out.und.drain(..).collect::<Vec<_>>() {
        if w.cover.covered(&f) {
            w.out.counts.settled += 1;
            w.out.counts.no += 1;
            match m {
                Mark::Exh => w.out.counts.und_exh -= 1,
                Mark::RExh => w.out.counts.und_rexh -= 1,
                Mark::Trunc => w.out.counts.und_trunc -= 1,
                Mark::Cap => w.out.counts.und_cap -= 1,
            }
        } else {
            kept.push((f, m));
        }
    }
    w.out.und = kept;
    for f in w.out.yes.iter() {
        if w.cover.covered(f) {
            let a = algo_of(&apart, f, n);
            panic!(
                "{}",
                format!(
                    "CONTRADICTION in apart part {idx}: fast_check certifies {} and a \
                     collected refutation covers it.  One of the two checkers is unsound; \
                     stopping rather than reporting either answer.",
                    a.code()
                )
            );
        }
    }
    if w.out.audit_fail > 0 {
        panic!(
            "{}",
            format!(
                "COVER AUDIT FAILED in apart part {idx}: {} of {} covered algorithms did not \
                 replay the certificate they are refuted by.  Every NO this program reports \
                 without running a checker rests on that replay, so the shard stops here.",
                w.out.audit_fail,
                w.out.audit_fail + w.out.audit_ok
            )
        );
    }
    // Mirror the audit tallies into the counters, so they reach the shard
    // total, the COUNTS record and `audit` mode by the same route as every
    // other number rather than by a second one that can disagree.
    w.out.counts.audit_ok = w.out.audit_ok;
    w.out.counts.audit_fail = w.out.audit_fail;
    w.out.counts.us_total = t_all.elapsed().as_micros() as u64;
    if w.out.complete {
        w.out.counts.check(&format!("apart part {idx} ({code})"));
    }
    w.out
}

/// The knobs of one sweep, carried together so the fingerprint can name all of
/// them and a resume can refuse a file written with different ones.
#[derive(Clone, Copy)]
struct SweepCfg {
    seed_fillings: u64,
    max_leaves: u64,
    cert_every: u64,
    cover_audit: u64,
    max_out: usize,
    /// one YES in this many is additionally put through the lasso search and
    /// required to come back UNKNOWN; 0 disables the control
    yes_crosscheck: u64,
    /// how often a worker says where it is inside one apart part; 0 silences it
    heartbeat: Duration,
}
// --------------------------------------------------------- the campaign plumbing

/// Identity of the build that wrote a results file.
///
/// `fingerprint` records what is being swept and how; this records the
/// *program*.  Without it a different binary with the same flags -- including
/// one with a broken quotient, or a broken pattern extraction -- could be
/// pointed at a finished directory and would report the previous build's totals
/// as its own.  `campaign-dual/README.md` records that failure as demonstrated,
/// not imagined.
///
/// It hashes the SOURCE, embedded at compile time, and not the executable:
/// `rustc -O` is not byte-reproducible, so hashing the binary would refuse to
/// resume after an honest rebuild.  The cost is that the file has to be called
/// `campaign_cover.rs` when it is compiled, which is the documented build
/// command; a rename is a loud compile error and never a silent wrong answer.
///
/// FNV-1a: this separates builds, it is not asked to resist anyone.
fn build_id() -> &'static str {
    static ID: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    ID.get_or_init(|| {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for b in include_str!("campaign_cover.rs").bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        format!("{h:016x}")
    })
}

/// Append lines under one lock, and stop on a write error.
///
/// `campaign/RESULTS.md` §2.5(7): the earlier program discarded write errors,
/// so on a full disk survivors would be counted and not written.  A result that
/// cannot be written is a lost result, and here it would also be a checkpoint
/// that claims work which was never recorded, so it is fatal.
///
/// `panic!` with a single literal does not interpolate under the 2015 edition,
/// which is what a plain `rustc -O` selects, so the messages are built first.
fn write_all(f: &Mutex<fs::File>, lines: &[String], what: &str) {
    if lines.is_empty() {
        return;
    }
    let mut g = f.lock().unwrap();
    let mut buf = String::new();
    for l in lines {
        buf.push_str(l);
        if !l.ends_with('\n') {
            buf.push('\n');
        }
    }
    g.write_all(buf.as_bytes())
        .unwrap_or_else(|e| panic!("{}", format!("writing {what}: {e}")));
    g.flush()
        .unwrap_or_else(|e| panic!("{}", format!("flushing {what}: {e}")));
}
// ------------------------------------------------------------------ phase 0
//
// Re-derive the residue of apart parts, from the whole class-L space, by the
// three escalating `--no-colocated` passes.  Nothing here reads
// `residue-3col-regular.txt`: that file is the cross-check at the end, and if
// the two disagree the program says so and stops rather than preferring either.
//
// `--no-colocated` forbids the Looks that observe the other robot at the
// looker's own position.  That only removes adversary choices, so a LIVELOCK
// found under it is a LIVELOCK of the full model (Lemma L3), and -- this is the
// point -- its execution consults no co-located rule, so it refutes every one
// of the 9^9 fillings at once.  It also means no search under it can ever earn
// `exh`: the graph is a subgraph, and `Opts::full_adversary` marks it `rexh`.

/// One pass of phase 0 over a list of class-L code strings.
#[allow(clippy::too_many_arguments)]
fn p0_filter(
    codes: &[String],
    o: &Opts,
    n: u32,
    threads: usize,
    label: &str,
    name: &str,
    log: &Mutex<fs::File>,
    passes: &HashMap<String, Vec<String>>,
    hb_every: Duration,
) -> Vec<String> {
    // Already finished in an earlier run of this same configuration?  Then it
    // is not re-run: `p0_resume` only keeps records whose fingerprint line
    // matches this build and these flags, so a record here was produced by an
    // identical pass.
    if let Some(v) = passes.get(name) {
        eprintln!("  {label}: {} in, {} out (resumed from the log)", codes.len(), v.len());
        return v.clone();
    }
    let next = AtomicUsize::new(0);
    let ndone = AtomicUsize::new(0);
    let keep: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let t = Instant::now();
    let hb = Mutex::new(Instant::now());
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut sr = mk_search(n, o);
                let mut mine = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= codes.len() {
                        break;
                    }
                    let a = Algo::parse(n, true, &codes[i])
                        .unwrap_or_else(|_| panic!("{}", format!("bad code {}", codes[i])));
                    if decide(&mut sr, &a, o).verdict == Verdict::Unknown {
                        mine.push(codes[i].clone());
                    }
                    let d = ndone.fetch_add(1, Ordering::Relaxed) + 1;
                    // These passes run at budgets a hundred times pass A's, so
                    // one of them is tens of minutes with nothing to show for
                    // it.  Say where it is.
                    if !hb_every.is_zero() {
                        let mut last = hb.lock().unwrap();
                        if last.elapsed() >= hb_every {
                            *last = Instant::now();
                            eprintln!(
                                "    .. {name}: {d}/{} decided, {} surviving, {:.0}s",
                                codes.len(),
                                mine.len() + keep.lock().unwrap().len(),
                                t.elapsed().as_secs_f64()
                            );
                        }
                    }
                }
                keep.lock().unwrap().extend(mine);
            });
        }
    });
    let mut v = keep.into_inner().unwrap();
    v.sort();
    eprintln!(
        "  {label}: {} in, {} out ({:.1?})",
        codes.len(),
        v.len(),
        t.elapsed()
    );
    let mut rec = format!("P0PASS {name}");
    for s in v.iter() {
        rec.push(' ');
        rec.push_str(s);
    }
    write_all(log, &[rec], "the phase 0 log");
    v
}

/// Pass A: the whole class-L space, one representative per colour-permutation
/// orbit, under `--no-colocated`.  Chunked, checkpointed and shardable: the
/// results file records every finished chunk by its exact bounds, so a resume
/// re-runs only chunks that are not in it and can never skip one.
fn p0_pass_a(
    args: &Args,
    o: &Opts,
    n: u32,
    threads: usize,
    log: &Mutex<fs::File>,
    done: &HashMap<(u64, u64), Vec<String>>,
) -> (Vec<String>, u64) {
    let src = Source::Digits { n, class_l: true, canonical: true };
    let space = src.space() as u64;
    let lo = space / args.shards * args.shard + args.shard.min(space % args.shards);
    let hi = space / args.shards * (args.shard + 1) + (args.shard + 1).min(space % args.shards);
    let chunk = args.p0_chunk;
    let nchunks = (hi - lo + chunk - 1) / chunk;
    eprintln!(
        "phase 0 pass A: {} class-L algorithms, shard {}/{} = [{lo}, {hi}) in {nchunks} chunks",
        space, args.shard, args.shards
    );
    let next = AtomicU64::new(0);
    let total = Mutex::new(Counts::default());
    let survivors: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let ndone = AtomicU64::new(0);
    let t0 = Instant::now();
    // chunks already in the log are folded in without re-running them
    let mut pre = Counts::default();
    for ((a, b), v) in done.iter() {
        pre.scanned += b - a;
        survivors.lock().unwrap().extend(v.iter().cloned());
    }
    total.lock().unwrap().add(&pre);
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut sr = mk_search(n, o);
                let (perms, inv) = permutations(n);
                let mut digits = vec![0u32; Algo::nrules(n, true)];
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= nchunks {
                        break;
                    }
                    let from = lo + k * chunk;
                    let to = (from + chunk).min(hi);
                    if done.contains_key(&(from, to)) {
                        continue;
                    }
                    let mut mine: Vec<String> = Vec::new();
                    let c = scan_range(
                        &src, o, &mut sr, from, to, &perms, &inv, &mut digits,
                        |a, _| mine.push(a.code()),
                    );
                    mine.sort();
                    let mut line = format!("P0A {from} {to} {} {}", c.scanned, c.considered);
                    for s in mine.iter() {
                        line.push(' ');
                        line.push_str(s);
                    }
                    write_all(log, &[line], "the phase 0 log");
                    total.lock().unwrap().add(&c);
                    survivors.lock().unwrap().extend(mine);
                    let d = ndone.fetch_add(1, Ordering::Relaxed) + 1;
                    if d % 16 == 0 || d == nchunks {
                        let el = t0.elapsed().as_secs_f64();
                        eprintln!(
                            "  pass A {:>5.1}%  {} chunks, {} survivors so far, {:.0}s elapsed, \
                             {:.0}s to go",
                            100.0 * d as f64 / nchunks as f64,
                            d,
                            survivors.lock().unwrap().len(),
                            el,
                            el * (nchunks as f64 / d as f64 - 1.0)
                        );
                    }
                }
            });
        }
    });
    let c = *total.lock().unwrap();
    let mut v = survivors.into_inner().unwrap();
    v.sort();
    v.dedup();
    eprintln!(
        "  pass A: scanned {} indices, considered {} canonical, {} survivors ({:.1?})",
        c.scanned,
        c.considered,
        v.len(),
        t0.elapsed()
    );
    (v, c.considered)
}

/// The whole of phase 0, and the cross-check against the file.
fn run_phase0(args: &Args, threads: usize) -> Vec<String> {
    let n = args.colors;
    let base = Opts {
        light: args.opts.light,
        no_colocated: true,
        budgets: args.p0_budgets,
        nbudgets: args.p0_nbudgets,
        final_budget: 0,
        final_mask: 1,
        skip_sync: false,
        skip_async: false,
        skip_bfs: false,
        skip_dfs: false,
        lean_bfs: false,
        flight_mask: FULL_FLIGHT_MASK,
        early_exit: true,
        witness_ceiling: args.opts.witness_ceiling,
    };
    let path = format!("{}/phase0-{}-of-{}.log", args.out, args.shard, args.shards);
    let fp = p0_fingerprint(args, &base);
    let (done, passes, file) = p0_resume(&path, &fp);
    let log = Mutex::new(file);
    let (mut v, _considered) = p0_pass_a(args, &base, n, threads, &log, &done);

    // pass B: the survivors again, at a much larger budget, breadth-first only
    let b = Opts {
        budgets: [args.p0_budget2, 0, 0, 0],
        nbudgets: 1,
        skip_dfs: true,
        lean_bfs: true,
        ..base
    };
    v = p0_filter(&v, &b, n, threads, "pass B (--budgets {} --skip-dfs --lean-bfs)", "B",
                  &log, &passes, args.cfg.heartbeat);

    // pass C: and once more with the flight sampling cut to the fraction 0,
    // which is a subset of the seven and so only removes adversary moves
    let c = Opts { flight_mask: 1, ..b };
    v = p0_filter(&v, &c, n, threads, "pass C (--flight-keep 0)", "C",
                  &log, &passes, args.cfg.heartbeat);
    write_all(&log, &[format!("P0DONE {}", v.len())], "the phase 0 log");
    for s in v.iter() {
        write_all(&log, &[format!("P0RES {s}")], "the phase 0 log");
    }
    v
}

fn p0_fingerprint(args: &Args, o: &Opts) -> String {
    format!(
        "phase0 colors={} light={:?} shard={}/{} chunk={} budgetsA={:?} budgetB={} \
         no_colocated={} build={}",
        args.colors, o.light, args.shard, args.shards, args.p0_chunk,
        &o.budgets[..o.nbudgets], args.p0_budget2, o.no_colocated, build_id()
    )
}

/// Read back a phase 0 log: the chunks it finished, and the file positioned to
/// append.  A log whose header does not match is refused, never guessed at.
fn p0_resume(
    path: &str,
    fp: &str,
) -> (HashMap<(u64, u64), Vec<String>>, HashMap<String, Vec<String>>, fs::File) {
    let mut done: HashMap<(u64, u64), Vec<String>> = HashMap::new();
    let mut passes: HashMap<String, Vec<String>> = HashMap::new();
    let mut keep = String::new();
    if let Ok(txt) = fs::read_to_string(path) {
        let mut lines = txt.lines();
        match lines.next() {
            Some(l) if l == fp => {}
            Some(_) => {
                eprintln!(
                    "refusing to resume from {path}: it was written by a different \
                     configuration or build.\nDelete it to restart this shard, or point \
                     --out somewhere else."
                );
                std::process::exit(2);
            }
            None => {}
        }
        keep.push_str(fp);
        keep.push('\n');
        for l in lines {
            let mut it = l.split_whitespace();
            let tag = it.next();
            // A finished later pass is recorded whole, so an interrupted run
            // does not repeat it.  Pass A is hours and passes B and C are not
            // cheap either; before this they were redone from scratch on every
            // resume, which is the kind of thing that turns one interruption
            // into a lost day.
            if tag == Some("P0PASS") {
                if let Some(name) = it.next() {
                    passes.insert(name.to_string(), it.map(|s| s.to_string()).collect());
                    keep.push_str(l);
                    keep.push('\n');
                }
                continue;
            }
            if tag != Some("P0A") {
                continue; // P0DONE / P0RES are summaries, recomputed every run
            }
            let a: u64 = match it.next().and_then(|t| t.parse().ok()) {
                Some(v) => v,
                None => continue,
            };
            let b: u64 = match it.next().and_then(|t| t.parse().ok()) {
                Some(v) => v,
                None => continue,
            };
            let _scanned = it.next();
            let _considered = it.next();
            let v: Vec<String> = it.map(|s| s.to_string()).collect();
            done.insert((a, b), v);
            keep.push_str(l);
            keep.push('\n');
        }
    } else {
        keep.push_str(fp);
        keep.push('\n');
    }
    // rewrite the file with exactly the records we accepted, so a half-written
    // last line cannot be mistaken for a finished chunk
    fs::write(path, &keep).unwrap_or_else(|e| panic!("{}", format!("writing {path}: {e}")));
    let f = fs::OpenOptions::new()
        .append(true)
        .open(path)
        .unwrap_or_else(|e| panic!("{}", format!("opening {path}: {e}")));
    (done, passes, f)
}

/// Compare what phase 0 derived with the file the repository carries.
fn cross_check(derived: &[String], path: &str) -> bool {
    let txt = match fs::read_to_string(path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("cross-check: cannot read {path}: {e}");
            return false;
        }
    };
    let mut want: Vec<String> = txt
        .lines()
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    want.sort();
    let mut got = derived.to_vec();
    got.sort();
    if got == want {
        println!("cross-check against {path}: {} apart parts, identical", got.len());
        return true;
    }
    println!(
        "cross-check against {path}: DIFFERS -- derived {}, file {}",
        got.len(),
        want.len()
    );
    for s in got.iter().filter(|s| !want.contains(s)).take(10) {
        println!("  only in the derivation: {s}");
    }
    for s in want.iter().filter(|s| !got.contains(s)).take(10) {
        println!("  only in the file      : {s}");
    }
    false
}
// --------------------------------------------------------------- the records
//
// The results file is also the checkpoint.  One apart part is one record,
// written under one lock and ended by its own `END` line, so a process killed
// at any moment resumes at an apart-part boundary: a record without its `END`
// is discarded on the next run and that apart part is swept again.  There is no
// second file to fall out of step with it.

const RESULT_MAGIC: &str = "campaign_cover-results 1";

fn fingerprint(args: &Args) -> String {
    let o = &args.opts;
    let c = &args.cfg;
    format!(
        "{RESULT_MAGIC}\n\
         what colors={} light={:?} residue={} shard={}/{}\n\
         how budgets={:?} final={}@{:07b} mask={:07b} skip_sync={} skip_dfs={} skip_bfs={} \
         lean_bfs={} early_exit={} witness_ceiling={}\n\
         cover seed_fillings={} max_leaves={} cert_every={} cover_audit={} max_out={} \
         yes_crosscheck={} flight_aware={}\n\
         who build={}",
        args.colors, o.light, residue_id(&args.residue), args.shard, args.shards,
        &o.budgets[..o.nbudgets], o.final_budget, o.final_mask, o.flight_mask,
        o.skip_sync, o.skip_dfs, o.skip_bfs, o.lean_bfs, o.early_exit, o.witness_ceiling,
        c.seed_fillings, c.max_leaves, c.cert_every, c.cover_audit, c.max_out,
        c.yes_crosscheck, args.flight_aware,
        build_id(),
    )
}

/// How the residue list is named in a results file's fingerprint.
///
/// NOT the path: the same file is `residue-3col-regular.txt` to `run.sh`,
/// which cd's into this directory, and `campaign-cover/residue-...` from the
/// repository root, so a path here would refuse to read back a results file
/// written from a different working directory -- a refusal with no content
/// behind it.  The basename plus a hash of the list itself is independent of
/// where the program was launched and is strictly stronger: it also catches a
/// residue file whose CONTENTS changed under the same name, which a path never
/// would.
fn residue_id(path: &str) -> String {
    let base = path.rsplit('/').next().unwrap_or(path);
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    if let Ok(t) = fs::read_to_string(path) {
        for l in t.lines() {
            for b in l.trim().bytes() {
                h ^= b as u64;
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
            h ^= 0xff;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    format!("{base}@{h:016x}")
}

fn fill_str(f: &Fill) -> String {
    f.iter().map(|d| (b'0' + d) as char).collect()
}

fn record_text(r: &ApartOut, capped: bool) -> String {
    let mut s = String::new();
    s.push_str(&format!("APART {} {}\n", r.idx, r.code));
    s.push_str(&format!(
        "ORDER {} {}\n",
        r.idx,
        r.order.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("")
    ));
    for p in r.pats.iter() {
        s.push_str(&format!("PAT {} {}\n", r.idx, p.show()));
    }
    for f in r.yes.iter() {
        s.push_str(&format!("YES {} {}\n", r.idx, fill_str(f)));
    }
    for (f, m) in r.und.iter() {
        s.push_str(&format!("UND {} {} {}\n", r.idx, m.tag(), fill_str(f)));
    }
    for (what, j) in r.certs.iter() {
        s.push_str(&format!("CERT {} {} {}\n", r.idx, what, j));
    }
    s.push_str(&format!(
        "AUDIT {} ok {} fail {} inside-broken {}/{}\n",
        r.idx, r.audit_ok, r.audit_fail, r.audit_inside_broken, r.audit_inside_tried
    ));
    if capped {
        s.push_str(&format!("CAPPED {}\n", r.idx));
    }
    s.push_str(&format!(
        "COUNTS {}{}\n",
        r.idx,
        r.counts.fields().iter().map(|v| format!(" {v}")).collect::<String>()
    ));
    s.push_str(&format!(
        "END {} {}\n",
        r.idx,
        if r.complete { "complete" } else { "INCOMPLETE" }
    ));
    s
}

/// What a results file already holds.
struct Resumed {
    done: HashMap<usize, ApartCounts>,
    incomplete: Vec<usize>,
    yes: Vec<(usize, String)>,
    und: Vec<(usize, String, String)>,
    pats: HashMap<usize, Vec<Pat>>,
    certs: Vec<(usize, String, String)>,
    /// certificates found in records that never reached `END complete`.
    ///
    /// The sweep is right to discard an unfinished apart part and redo it: its
    /// COUNTS are a partial tally and must not be added to anything.  But a
    /// certificate is not a tally -- it is a self-contained execution that
    /// either replays or does not -- so throwing it away costs evidence and
    /// buys no soundness.  `certs` emits these too, counted separately.
    certs_partial: Vec<(usize, String, String)>,
    audit_ok: u64,
    audit_fail: u64,
}

/// Read a results file, keeping exactly the records that reached their `END`
/// line, and rewrite it so that a half-written record cannot be mistaken for a
/// finished one.  A file whose header does not match the run is refused.
fn resume(path: &str, fp: &str, rewrite: bool) -> (Resumed, Option<fs::File>) {
    let mut r = Resumed {
        done: HashMap::new(),
        incomplete: Vec::new(),
        yes: Vec::new(),
        und: Vec::new(),
        pats: HashMap::new(),
        certs: Vec::new(),
        certs_partial: Vec::new(),
        audit_ok: 0,
        audit_fail: 0,
    };
    let mut keep = String::new();
    if let Ok(txt) = fs::read_to_string(path) {
        let nl = fp.lines().count();
        let head: String = txt.lines().take(nl).collect::<Vec<_>>().join("\n");
        if !txt.is_empty() && head != *fp {
            eprintln!(
                "refusing to use {path}: it describes a different run.\n\
                 A results file that does not match would mix two checkers' answers into \
                 one count."
            );
            for (a, b) in head.lines().zip(fp.lines()) {
                if a != b {
                    eprintln!("  file   : {a}");
                    eprintln!("  wanted : {b}");
                }
            }
            std::process::exit(2);
        }
        keep.push_str(fp);
        keep.push('\n');
        // a record is kept only once its END line has been seen
        let mut pend: Vec<String> = Vec::new();
        let mut p_yes: Vec<(usize, String)> = Vec::new();
        let mut p_und: Vec<(usize, String, String)> = Vec::new();
        let mut p_cert: Vec<(usize, String, String)> = Vec::new();
        let mut p_pat: Vec<(usize, Pat)> = Vec::new();
        let mut p_counts: Option<(usize, ApartCounts)> = None;
        let mut p_audit = (0u64, 0u64);
        for l in txt.lines().skip(nl) {
            let mut it = l.split_whitespace();
            let tag = it.next().unwrap_or("");
            match tag {
                "APART" => {
                    pend.clear();
                    p_yes.clear();
                    p_und.clear();
                    p_cert.clear();
                    p_pat.clear();
                    p_counts = None;
                    p_audit = (0, 0);
                    pend.push(l.to_string());
                }
                "YES" => {
                    let i: usize = it.next().and_then(|t| t.parse().ok()).unwrap_or(usize::MAX);
                    if let Some(f) = it.next() {
                        p_yes.push((i, f.to_string()));
                    }
                    pend.push(l.to_string());
                }
                "UND" => {
                    let i: usize = it.next().and_then(|t| t.parse().ok()).unwrap_or(usize::MAX);
                    let m = it.next().unwrap_or("?").to_string();
                    if let Some(f) = it.next() {
                        p_und.push((i, m, f.to_string()));
                    }
                    pend.push(l.to_string());
                }
                "PAT" => {
                    let i: usize = it.next().and_then(|t| t.parse().ok()).unwrap_or(usize::MAX);
                    if let Some(p) = it.next().and_then(Pat::parse) {
                        p_pat.push((i, p));
                    }
                    pend.push(l.to_string());
                }
                "CERT" => {
                    let i: usize = it.next().and_then(|t| t.parse().ok()).unwrap_or(usize::MAX);
                    let what = it.next().unwrap_or("?").to_string();
                    let j = l.splitn(4, ' ').nth(3).unwrap_or("").to_string();
                    p_cert.push((i, what, j));
                    pend.push(l.to_string());
                }
                "AUDIT" => {
                    let _ = it.next();
                    let _ = it.next();
                    p_audit.0 = it.next().and_then(|t| t.parse().ok()).unwrap_or(0);
                    let _ = it.next();
                    p_audit.1 = it.next().and_then(|t| t.parse().ok()).unwrap_or(0);
                    pend.push(l.to_string());
                }
                "COUNTS" => {
                    let i: usize = it.next().and_then(|t| t.parse().ok()).unwrap_or(usize::MAX);
                    let v: Vec<u64> = it.filter_map(|t| t.parse().ok()).collect();
                    if v.len() == 20 {
                        p_counts = Some((i, ApartCounts::from_fields(&v)));
                    }
                    pend.push(l.to_string());
                }
                "END" => {
                    let i: usize = it.next().and_then(|t| t.parse().ok()).unwrap_or(usize::MAX);
                    let how = it.next().unwrap_or("");
                    pend.push(l.to_string());
                    if how == "complete" {
                        if let Some((j, c)) = p_counts {
                            if j == i {
                                r.done.insert(i, c);
                                r.yes.extend(p_yes.drain(..));
                                r.und.extend(p_und.drain(..));
                                r.certs.extend(p_cert.drain(..));
                                for (k, p) in p_pat.drain(..) {
                                    r.pats.entry(k).or_insert_with(Vec::new).push(p);
                                }
                                r.audit_ok += p_audit.0;
                                r.audit_fail += p_audit.1;
                                for x in pend.iter() {
                                    keep.push_str(x);
                                    keep.push('\n');
                                }
                            }
                        }
                    } else {
                        r.incomplete.push(i);
                        r.certs_partial.extend(p_cert.drain(..));
                    }
                    p_yes.clear();
                    p_und.clear();
                    p_cert.clear();
                    p_pat.clear();
                    p_counts = None;
                    p_audit = (0, 0);
                    pend.clear();
                }
                _ => pend.push(l.to_string()),
            }
        }
    } else {
        keep.push_str(fp);
        keep.push('\n');
    }
    if !rewrite {
        return (r, None);
    }
    fs::write(path, &keep).unwrap_or_else(|e| panic!("{}", format!("writing {path}: {e}")));
    let f = fs::OpenOptions::new()
        .append(true)
        .open(path)
        .unwrap_or_else(|e| panic!("{}", format!("opening {path}: {e}")));
    (r, Some(f))
}

fn read_list(path: &str) -> Vec<String> {
    let txt = fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("{}", format!("reading {path}: {e}")));
    let mut v: Vec<String> = txt
        .lines()
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    v.sort();
    v.dedup();
    v
}

// --------------------------------------------------------------- the sweep

fn run_sweep(args: &Args, threads: usize, parts: Option<Vec<usize>>) {
    let n = args.colors;
    let residue = read_list(&args.residue);
    let certified = if args.certified.is_empty() { Vec::new() } else { read_list(&args.certified) };
    for c in certified.iter() {
        if !residue.binary_search(c).is_ok() {
            eprintln!(
                "the certified algorithm {c} is not among the {} residue apart parts.  \
                 Either the residue file or the certified file is wrong; stopping.",
                residue.len()
            );
            std::process::exit(2);
        }
    }
    println!(
        "{} residue apart parts; {} of them are class-L algorithms fast_check certifies",
        residue.len(),
        certified.len()
    );
    let mine: Vec<usize> = match parts {
        Some(v) => v,
        None => (0..residue.len()).filter(|i| (*i as u64) % args.shards == args.shard).collect(),
    };
    let path = format!("{}/results-{}-of-{}.log", args.out, args.shard, args.shards);
    let fp = fingerprint(args);
    let (prev, file) = resume(&path, &fp, true);
    let log = Mutex::new(file.unwrap());
    let todo: Vec<usize> = mine.iter().copied().filter(|i| !prev.done.contains_key(i)).collect();
    println!(
        "shard {}/{}: {} apart parts, {} already in {path}, {} to do",
        args.shard,
        args.shards,
        mine.len(),
        mine.len() - todo.len(),
        todo.len()
    );
    if !prev.incomplete.is_empty() {
        println!(
            "  {} earlier record(s) were INCOMPLETE (--max-leaves) and are redone: {:?}",
            prev.incomplete.len(),
            &prev.incomplete[..prev.incomplete.len().min(10)]
        );
    }

    let total = Mutex::new({
        let mut c = ApartCounts::default();
        for v in prev.done.values() {
            c.add(v);
        }
        c
    });
    let nparts_done = AtomicUsize::new(prev.done.len());
    let next = AtomicUsize::new(0);
    let t0 = Instant::now();
    let nmine = mine.len();
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut sr = mk_search(n, &args.opts);
                let mut ck = over::Checker::with(n, args.opts.light, args.flight_aware);
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= todo.len() {
                        break;
                    }
                    let i = todo[k];
                    let r = sweep_apart(i, &residue[i], &args.opts, n, &mut sr, &mut ck, &args.cfg);
                    let capped = r.counts.pats as usize > r.pats.len()
                        || r.counts.yes as usize > r.yes.len()
                        || r.counts.und() as usize > r.und.len();
                    write_all(&log, &[record_text(&r, capped)], "the results file");
                    let mut t = total.lock().unwrap();
                    t.add(&r.counts);
                    let d = nparts_done.fetch_add(1, Ordering::Relaxed) + 1;
                    let el = t0.elapsed().as_secs_f64();
                    println!(
                        "[{d}/{nmine}] apart {i} {}  tested {} covered {} | NO {} YES {} \
                         UND(looked) {} CUTOFF {} rexh {} | pats {} settled {} | {:.1}s  \
                         running: NO {} YES {} UND(looked) {} CUTOFF {}",
                        if r.complete { "complete" } else { "INCOMPLETE" },
                        r.counts.tested,
                        r.counts.covered,
                        r.counts.no,
                        r.counts.yes,
                        r.counts.und_looked(),
                        r.counts.und_cutoff(),
                        r.counts.und_rexh,
                        r.counts.pats,
                        r.counts.settled,
                        r.counts.us_total as f64 / 1e6,
                        t.no,
                        t.yes,
                        t.und_looked(),
                        t.und_cutoff()
                    );
                    let _ = el;
                    std::io::stdout().flush().ok();
                }
            });
        }
    });
    let c = *total.lock().unwrap();
    let (r2, _) = resume(&path, &fp, false);
    print_summary(args, &c, &r2, mine.len(), t0.elapsed());
}

fn print_summary(args: &Args, c: &ApartCounts, r: &Resumed, nmine: usize, el: Duration) {
    let total = 9u128.pow(9) * nmine as u128;
    println!();
    println!("================ shard {}/{} ================", args.shard, args.shards);
    println!("apart parts swept        : {} of {}", r.done.len(), nmine);
    println!("fillings accounted for   : {} of {}", c.covered as u128 + c.tested as u128, total);
    println!("  covered by a pattern   : {:>16}  (NO, no checker run)", c.covered);
    println!("  handed to a checker    : {:>16}", c.tested);
    println!();
    // The campaign's NO is `covered + no`.  Printing `c.no` alone reported 55
    // for an apart part in which 387 105 506 fillings are refuted, because the
    // ones a pattern covers never reach `leaf()` and so are counted only in
    // `covered`.
    println!(
        "NO  (lasso_check refutes): {:>16}  ({} by its own checker run, {} by a replayed pattern)",
        c.covered + c.no,
        c.no,
        c.covered
    );
    println!("YES (fast_check certifies): {:>15}", c.yes);
    println!("UNDECIDED                : {:>16}", c.und());
    println!("  the checkers LOOKED    : {:>16}  exh", c.und_exh);
    println!("  restricted adversary   : {:>16}  rexh (a subgraph: nothing follows)", c.und_rexh);
    println!("  the budget RAN OUT     : {:>16}  trunc", c.und_trunc);
    println!("  a successor was CAPPED : {:>16}  cap", c.und_cap);
    println!();
    println!("patterns collected       : {:>16}", c.pats);
    println!("refutations with no replayable lasso: {:>5}  (NO, but no coverage)", c.no_nopattern);
    println!("undecided later covered  : {:>16}  (re-classified NO by `settle`)", c.settled);
    println!("YES cross-checked by the lasso search: {:>11}  (all came back UNKNOWN)", c.crosschecked);
    // From the in-memory totals, which include apart parts that did not
    // finish -- NOT from the re-read results file, which keeps only completed
    // records.  Reading these two from different places made a shard that hit
    // `--max-leaves` print `0 ok, 0 failed` directly under verdict counts that
    // did include it, so a control that had in fact run 170 times and failed
    // none looked like a control that had never run.
    println!(
        "cover audit              : {} ok, {} failed{}",
        c.audit_ok,
        c.audit_fail,
        if r.done.len() < nmine { "  (including apart parts that did not finish)" } else { "" }
    );
    println!("tree nodes visited       : {:>16}", c.visits);
    println!("covered-tests            : {:>16}", c.covertests);
    println!();
    if c.tested > 0 {
        println!(
            "rates: decide {:.3} ms/filling | fast_check {:.3} ms/filling | witness {:.3} ms/pattern",
            c.us_decide as f64 / c.tested as f64 / 1000.0,
            c.us_fast as f64 / (c.yes + c.und()).max(1) as f64 / 1000.0,
            c.us_witness as f64 / c.pats.max(1) as f64 / 1000.0
        );
    }
    if c.covertests > 0 {
        println!(
            "       covered-test {:.0} ns  ({} tests over {} visits)",
            c.us_total.saturating_sub(c.us_decide + c.us_fast + c.us_witness) as f64 * 1000.0
                / c.covertests as f64,
            c.covertests,
            c.visits
        );
    }
    println!("wall                     : {:.1?}", el);
    if r.done.len() == nmine {
        println!();
        println!("SPACE EXHAUSTED: every filling of every apart part of this shard is accounted");
        println!("for.  A covered filling is NO on the strength of a refutation of another");
        println!("filling, replayed against it; a tested one is NO, YES or UNDECIDED on its own.");
    } else {
        println!();
        println!(
            "INCOMPLETE: {} of {} apart parts of this shard were not finished.  The counts \
             above are of the finished ones only.",
            nmine - r.done.len(),
            nmine
        );
    }
    println!();
    println!(
        "UNDECIDED is not evidence that an algorithm works.  It says only that fast_check \
         did not\ncertify it and lasso_check did not refute it at these budgets."
    );
}
// ------------------------------------------------------------------- the CLI

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Selftest,
    Phase0,
    Sweep,
    Probe,
    Verify,
    Bench,
    Census,
    Audit,
    Certs,
}

struct Args {
    mode: Mode,
    colors: u32,
    opts: Opts,
    cfg: SweepCfg,
    shard: u64,
    shards: u64,
    threads: usize,
    out: String,
    residue: String,
    certified: String,
    p0_budgets: [usize; 4],
    p0_nbudgets: usize,
    p0_budget2: usize,
    p0_chunk: u64,
    parts: Vec<usize>,
    nparts: usize,
    full_selftest: bool,
    /// use the repaired over-approximation for YES.  `false` reproduces
    /// `src/bin/fast_check.rs` exactly, which is NOT sound for a
    /// distance-aware algorithm; it is there to be compared against.
    flight_aware: bool,
    code: String,
    bench_n: usize,
}

fn usage() -> ! {
    eprintln!(
        "campaign_cover -- every three-colour distance-aware algorithm neither checker decides

  rustc -O -o campaign_cover campaign_cover.rs

USAGE
  campaign_cover [OPTIONS] <MODE>

MODES
  selftest        the controls run.sh gates on; `--full` adds the two long ones
  phase0          re-derive the residue apart parts and cross-check the file
  sweep           phase 1: the cover sweep over the residue   (the campaign)
  probe           phase 1 on a few apart parts, with the rates and a projection
  verify CODE     decide one 18-rule code string with both checkers
  bench           the two rates that size the job
  census          how many fillings no pattern can cover, sampled over the
                  residue: the number the whole projection turns on
  audit           re-read a shard's results file and re-check its accounting
  certs           pull the certificates out of a results file as a JSON array

THE SPACE
  Phase 0 refutes 64 579 629 of the 64 580 166 canonical apart parts without
  ever consulting a co-located rule (--no-colocated, Lemma L3), so every
  distance-aware algorithm carrying one of them is NO.  Phase 1 sweeps the
  9^9 = 387 420 489 fillings of the co-located rules of each of the 537 that are
  left, skipping the ones a collected refutation already covers.

OPTIONS
  --light atomic|regular|safe   light consistency                [regular]
  -j, --threads N               worker threads                   [cores]
  --shard I/N                   this machine's share of the work  [0/1]
  --budgets a,b,...             escalating state budgets, phase 1 [20000,400000]
  --final-budget N              budget of the restricted final pass    [400000]
  --final-keep LIST             its flight samples (0..6)                   [0]
  --flight-keep LIST            flight samples of the main passes [0,1,2,3,4,5,6]
  --skip-dfs --skip-bfs --skip-sync --lean-bfs --no-early-exit
  --witness-ceiling N           largest graph rebuilt for a lasso     [400000]
  --seed-fillings N             sample that seeds the cover and fixes the
                                walk order, per apart part                [64]
  --max-leaves N                stop an apart part after this many checker
                                runs and mark it INCOMPLETE          [50000000]
  --cert-every K                write a certificate for one pattern in K  [100]
  --cover-audit M               replay each certificate against M covered
                                algorithms; 0 disables the control          [2]
  --yes-crosscheck K            put one YES in K through the lasso search too
                                and require UNKNOWN; 0 disables              [256]
  --heartbeat SEC               how often a worker reports progress from inside
                                one apart part, which at the measured rate takes
                                of the order of a day; 0 silences it      [300]
  --max-out N                   cap on lines of each kind per apart part
                                (counts stay exact; the record says CAPPED)
                                                                    [1000000]
  --residue FILE                the 537, for phase 1 and for the phase 0
                                cross-check   [campaign-cover/residue-3col-regular.txt]
  --certified FILE              the 7         [campaign-cover/certified-3col-regular.txt]
  --out DIR                     where the results file lives               [.]
  --parts i,j,k | --nparts K    probe: which apart parts
  --p0-budgets a,b              phase 0 pass A budgets           [20000,400000]
  --p0-budget2 N                phase 0 passes B and C budget       [12800000]
  --p0-chunk N                  phase 0 checkpoint granularity       [1048576]
  --bench-n N                   bench: fillings per apart part           [200]
  --plain-fast-check            decide YES with `src/bin/fast_check.rs` exactly
                                as it stands, instead of the flight-aware
                                repair.  That checker is NOT sound for a
                                distance-aware algorithm -- see `verify` and
                                --selftest -- so this is for comparison only
  --full                        selftest: include the long cases

WHAT THE THREE ANSWERS MEAN
  NO         lasso_check exhibited a fair gather-free execution.  A theorem.
  YES        fast_check certified it.  A theorem.
  UNDECIDED  neither.  NOT evidence that the algorithm works.  The summary
             always splits it into `exh` (the checker looked at the whole graph)
             and `trunc`/`cap` (the checker was cut off), because those are not
             the same statement.
"
    );
    std::process::exit(2)
}

fn parse_mask(s: &str) -> u8 {
    let mut m = 0u8;
    for t in s.split(',') {
        let t = t.trim();
        if t.is_empty() {
            continue;
        }
        match t.parse::<u32>() {
            Ok(i) if (i as usize) < SAMPLES.len() => m |= 1 << i,
            _ => {
                eprintln!("bad flight sample `{t}`: the seven are 0..6");
                std::process::exit(2);
            }
        }
    }
    if m & 1 == 0 {
        // sample 0 is also the reading used when the other robot is not in
        // flight, so a mask without it is not a model
        eprintln!("the flight mask must contain 0");
        std::process::exit(2);
    }
    m
}

fn parse_budgets(s: &str) -> ([usize; 4], usize) {
    let v: Vec<usize> = s
        .split(',')
        .filter(|t| !t.trim().is_empty())
        .map(|t| {
            t.trim().parse().unwrap_or_else(|_| {
                eprintln!("bad budget `{t}`");
                std::process::exit(2)
            })
        })
        .collect();
    if v.is_empty() || v.len() > 4 {
        eprintln!("give one to four budgets");
        std::process::exit(2);
    }
    let mut b = [0usize; 4];
    b[..v.len()].copy_from_slice(&v);
    (b, v.len())
}

fn parse_args() -> Args {
    let mut a = Args {
        mode: Mode::Sweep,
        colors: 3,
        opts: Opts {
            light: Light::Regular,
            no_colocated: false,
            budgets: [20_000, 400_000, 0, 0],
            nbudgets: 2,
            final_budget: 400_000,
            final_mask: 1,
            skip_sync: false,
            skip_async: false,
            skip_bfs: false,
            skip_dfs: false,
            lean_bfs: false,
            flight_mask: FULL_FLIGHT_MASK,
            early_exit: true,
            witness_ceiling: 400_000,
        },
        cfg: SweepCfg {
            seed_fillings: 64,
            max_leaves: 50_000_000,
            cert_every: 100,
            cover_audit: 2,
            max_out: 1_000_000,
            yes_crosscheck: 256,
            heartbeat: Duration::from_secs(300),
        },
        shard: 0,
        shards: 1,
        threads: 0,
        out: ".".to_string(),
        residue: "campaign-cover/residue-3col-regular.txt".to_string(),
        certified: "campaign-cover/certified-3col-regular.txt".to_string(),
        p0_budgets: [20_000, 400_000, 0, 0],
        p0_nbudgets: 2,
        p0_budget2: 12_800_000,
        p0_chunk: 1 << 20,
        parts: Vec::new(),
        nparts: 2,
        full_selftest: false,
        flight_aware: true,
        code: String::new(),
        bench_n: 200,
    };
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    let mut got_mode = false;
    let need = |i: &mut usize, argv: &[String]| -> String {
        *i += 1;
        if *i >= argv.len() {
            eprintln!("{} needs a value", argv[*i - 1]);
            std::process::exit(2);
        }
        argv[*i].clone()
    };
    while i < argv.len() {
        let s = argv[i].clone();
        match s.as_str() {
            "-h" | "--help" => usage(),
            "--light" => {
                a.opts.light = match need(&mut i, &argv).as_str() {
                    "atomic" => Light::Atomic,
                    "regular" => Light::Regular,
                    "safe" => Light::Safe,
                    x => {
                        eprintln!("unknown light `{x}`");
                        std::process::exit(2)
                    }
                }
            }
            "-j" | "--threads" => a.threads = need(&mut i, &argv).parse().unwrap_or(0),
            "--shard" => {
                let v = need(&mut i, &argv);
                let (x, y) = v.split_once('/').unwrap_or_else(|| {
                    eprintln!("--shard wants I/N");
                    std::process::exit(2)
                });
                a.shard = x.parse().unwrap_or(0);
                a.shards = y.parse().unwrap_or(1);
                if a.shards == 0 || a.shard >= a.shards {
                    eprintln!("--shard I/N needs 0 <= I < N");
                    std::process::exit(2);
                }
            }
            "--budgets" => {
                let (b, k) = parse_budgets(&need(&mut i, &argv));
                a.opts.budgets = b;
                a.opts.nbudgets = k;
            }
            "--p0-budgets" => {
                let (b, k) = parse_budgets(&need(&mut i, &argv));
                a.p0_budgets = b;
                a.p0_nbudgets = k;
            }
            "--p0-budget2" => a.p0_budget2 = need(&mut i, &argv).parse().unwrap_or(12_800_000),
            "--p0-chunk" => a.p0_chunk = need(&mut i, &argv).parse().unwrap_or(1 << 20),
            "--final-budget" => a.opts.final_budget = need(&mut i, &argv).parse().unwrap_or(0),
            "--final-keep" => a.opts.final_mask = parse_mask(&need(&mut i, &argv)),
            "--flight-keep" => a.opts.flight_mask = parse_mask(&need(&mut i, &argv)),
            "--witness-ceiling" => {
                a.opts.witness_ceiling = need(&mut i, &argv).parse().unwrap_or(400_000)
            }
            "--skip-sync" => a.opts.skip_sync = true,
            "--skip-async" => a.opts.skip_async = true,
            "--skip-dfs" => a.opts.skip_dfs = true,
            "--skip-bfs" => a.opts.skip_bfs = true,
            "--lean-bfs" => a.opts.lean_bfs = true,
            "--no-early-exit" => a.opts.early_exit = false,
            "--seed-fillings" => a.cfg.seed_fillings = need(&mut i, &argv).parse().unwrap_or(64),
            "--max-leaves" => a.cfg.max_leaves = need(&mut i, &argv).parse().unwrap_or(u64::MAX),
            "--cert-every" => a.cfg.cert_every = need(&mut i, &argv).parse().unwrap_or(100),
            "--cover-audit" => a.cfg.cover_audit = need(&mut i, &argv).parse().unwrap_or(2),
            "--yes-crosscheck" => {
                a.cfg.yes_crosscheck = need(&mut i, &argv).parse().unwrap_or(256)
            }
            "--max-out" => a.cfg.max_out = need(&mut i, &argv).parse().unwrap_or(1_000_000),
            "--heartbeat" => {
                a.cfg.heartbeat =
                    Duration::from_secs(need(&mut i, &argv).parse().unwrap_or(300))
            }
            "--residue" => a.residue = need(&mut i, &argv),
            "--certified" => a.certified = need(&mut i, &argv),
            "--out" => a.out = need(&mut i, &argv),
            "--bench-n" => a.bench_n = need(&mut i, &argv).parse().unwrap_or(200),
            "--nparts" => a.nparts = need(&mut i, &argv).parse().unwrap_or(2),
            "--parts" => {
                a.parts = need(&mut i, &argv)
                    .split(',')
                    .filter_map(|t| t.trim().parse().ok())
                    .collect()
            }
            "--full" => a.full_selftest = true,
            "--plain-fast-check" => a.flight_aware = false,
            "selftest" | "--selftest" => {
                a.mode = Mode::Selftest;
                got_mode = true;
            }
            "phase0" => {
                a.mode = Mode::Phase0;
                got_mode = true;
            }
            "sweep" => {
                a.mode = Mode::Sweep;
                got_mode = true;
            }
            "probe" => {
                a.mode = Mode::Probe;
                got_mode = true;
            }
            "bench" => {
                a.mode = Mode::Bench;
                got_mode = true;
            }
            "census" => {
                a.mode = Mode::Census;
                got_mode = true;
            }
            "audit" => {
                a.mode = Mode::Audit;
                got_mode = true;
            }
            "certs" => {
                a.mode = Mode::Certs;
                got_mode = true;
            }
            "verify" => {
                a.mode = Mode::Verify;
                got_mode = true;
                a.code = need(&mut i, &argv);
            }
            x => {
                eprintln!("unknown argument `{x}`");
                usage();
            }
        }
        i += 1;
    }
    if !got_mode {
        usage();
    }
    if a.threads == 0 {
        a.threads = thread::available_parallelism().map(|v| v.get()).unwrap_or(4);
    }
    a.residue = resolve_data_path(&a.residue);
    a.certified = resolve_data_path(&a.certified);
    a
}

/// Find a data file that ships beside this program.
///
/// The defaults name the two files as they sit in the repository, which is
/// right only when the working directory is the repository root.  It is not,
/// in the two cases that matter most: `run.sh` cd's into its own directory
/// before launching, and a server is sent `campaign-cover/` alone.  Both of
/// those used to abort on the default path.
///
/// So a path that does not exist as given is looked for by its basename in
/// the working directory, beside the executable, and under `campaign-cover/`.
/// A path that exists as given is returned untouched, so an explicit
/// `--residue` always wins and nothing is ever silently substituted for a
/// file the user named.  A path that resolves nowhere is returned unchanged,
/// so the reader's error message still names the file that was asked for.
fn resolve_data_path(p: &str) -> String {
    if p.is_empty() || fs::metadata(p).is_ok() {
        return p.to_string();
    }
    let base = p.rsplit('/').next().unwrap_or(p);
    let mut cands = vec![base.to_string(), format!("campaign-cover/{base}")];
    if let Ok(exe) = std::env::current_exe() {
        if let Some(d) = exe.parent() {
            cands.push(format!("{}/{}", d.display(), base));
        }
    }
    for c in cands {
        if fs::metadata(&c).is_ok() {
            return c;
        }
    }
    p.to_string()
}

// ---------------------------------------------------------- the other modes

fn mode_verify(args: &Args) {
    let n = args.colors;
    let class_l = !args.code.contains('s');
    let a = Algo::parse(n, class_l, &args.code).unwrap_or_else(|e| {
        eprintln!("cannot parse the code string: {e}");
        std::process::exit(2)
    });
    let mut sr = mk_search(n, &args.opts);
    let out = decide(&mut sr, &a, &args.opts);
    let mut ck = over::Checker::with(n, args.opts.light, args.flight_aware);
    let mut other = over::Checker::with(n, args.opts.light, !args.flight_aware);
    println!("algorithm       : {}", a.code());
    println!("fast_check FSYNC: {}", if over::check_fsync(&a) { "PASS" } else { "fail" });
    println!("fast_check SSYNC: {}", if over::check_ssync(&a) { "PASS" } else { "fail" });
    let yes = ck.check(&a);
    let yes_other = other.check(&a);
    println!(
        "ASYNC {:<10}: {}",
        if args.flight_aware { "flight-aware" } else { "as fast_check" },
        if yes { "PASS" } else { "fail" }
    );
    println!(
        "ASYNC {:<10}: {}",
        if args.flight_aware { "as fast_check" } else { "flight-aware" },
        if yes_other { "PASS" } else { "fail" }
    );
    if yes != yes_other {
        println!(
            "                  the two disagree.  `fast_check` decides which rule table a \n\
             \x20                 Look consults from the distance between the ACTUAL \n\
             \x20                 positions; the continuous model decides it from the \n\
             \x20                 OBSERVED one, which while the other robot is in flight \n\
             \x20                 may be any point of its segment, the looker's own \n\
             \x20                 included.  Only the flight-aware answer is a proof."
        );
    }
    println!(
        "lasso_check     : {}  stage {:?} mark {} states {} budget {}",
        if out.verdict == Verdict::Livelock { "LIVELOCK" } else { "UNKNOWN " },
        out.stage,
        out.mark.tag(),
        out.states,
        out.budget
    );
    let verdict = if out.verdict == Verdict::Livelock {
        "NO"
    } else if yes {
        "YES"
    } else {
        "UNDECIDED"
    };
    println!("verdict         : {verdict}");
    if verdict == "UNDECIDED" {
        println!(
            "                  (the checkers disagree with nobody: this says only that \n\
             \x20                  fast_check did not certify it and lasso_check did not \n\
             \x20                  refute it at these budgets -- marker {})",
            out.mark.tag()
        );
    }
    if !class_l {
        println!("co-located rules fast_check can reach: {:09b}", ck.coloc_slots(&a));
    }
    if out.verdict == Verdict::Livelock {
        let mut cert = None;
        match pattern_of(&a, &args.opts, n, &out, &mut cert) {
            Some(p) => {
                println!("pattern         : {}  covers 9^{} = {} fillings",
                         p.show(), 9 - p.mask.count_ones(), p.weight());
                if let Some(c) = cert {
                    println!("{}", cert_json(&a, &c));
                }
            }
            None => println!("pattern         : none (no replayable lasso at this ceiling)"),
        }
    }
}

/// The two rates that size the job, measured on the population the job runs on.
fn mode_bench(args: &Args) {
    let n = args.colors;
    let residue = read_list(&args.residue);
    let picks: Vec<usize> = if !args.parts.is_empty() {
        args.parts.clone()
    } else {
        (0..args.nparts.max(2)).map(|k| k * residue.len() / args.nparts.max(2)).collect()
    };
    println!(
        "measuring on {} residue apart part(s) at {} fillings each, {:?} lights, budgets {:?}",
        picks.len(), args.bench_n, args.opts.light, &args.opts.budgets[..args.opts.nbudgets]
    );
    let mut sr = mk_search(n, &args.opts);
    let mut ck = over::Checker::with(n, args.opts.light, args.flight_aware);
    for &i in picks.iter() {
        let code = &residue[i];
        let apart = apart_of(code, n).expect("class-L code");
        let mut rng = Rng::new(0xBEEF ^ i as u64);
        let (mut us_dec, mut us_wit, mut us_fast) = (0u64, 0u64, 0u64);
        let (mut nno, mut nyes, mut nund, mut npat, mut nnopat) = (0, 0, 0, 0, 0);
        let mut sizes = [0u32; 10];
        for _ in 0..args.bench_n {
            let f = rng.fill();
            let a = algo_of(&apart, &f, n);
            let t = Instant::now();
            let out = decide(&mut sr, &a, &args.opts);
            us_dec += t.elapsed().as_micros() as u64;
            if out.verdict == Verdict::Livelock {
                nno += 1;
                let t = Instant::now();
                let mut cert = None;
                let p = pattern_of(&a, &args.opts, n, &out, &mut cert);
                us_wit += t.elapsed().as_micros() as u64;
                match p {
                    Some(p) => {
                        npat += 1;
                        sizes[p.mask.count_ones() as usize] += 1;
                    }
                    None => nnopat += 1,
                }
            } else {
                let t = Instant::now();
                let ok = ck.check(&a);
                us_fast += t.elapsed().as_micros() as u64;
                if ok {
                    nyes += 1
                } else {
                    nund += 1
                }
            }
        }
        let k = args.bench_n as f64;
        println!();
        println!("apart part {i}: {code}");
        println!(
            "  NO {nno}  YES {nyes}  UNDECIDED {nund}   patterns {npat}  no replayable lasso {nnopat}"
        );
        println!(
            "  decide        {:8.3} ms/filling   ({:.0} fillings/core-hour)",
            us_dec as f64 / k / 1000.0,
            3.6e9 / (us_dec as f64 / k)
        );
        if npat > 0 {
            println!("  witness       {:8.3} ms/pattern", us_wit as f64 / npat as f64 / 1000.0);
        }
        if nyes + nund > 0 {
            println!(
                "  fast_check    {:8.3} ms/filling",
                us_fast as f64 / (nyes + nund) as f64 / 1000.0
            );
        }
        let mut tot = 0u128;
        for s in 0..10 {
            if sizes[s] > 0 {
                let w = 9u128.pow(9 - s as u32);
                tot += sizes[s] as u128 * w;
                println!(
                    "  patterns reading {s} of 9 rules: {:4}   each covers 9^{} = {}",
                    sizes[s], 9 - s, w
                );
            }
        }
        if npat > 0 {
            println!(
                "  mean coverage per pattern: {} fillings = {:.4}% of 9^9",
                tot / npat as u128,
                100.0 * (tot as f64 / npat as f64) / 387_420_489.0
            );
        }
    }
    bench_covertest();
}

/// The other rate: how long the cover test itself takes, at the pattern counts
/// the sweep reaches.
fn bench_covertest() {
    println!();
    println!("covered-test rate (the test the walk pays at every node it visits):");
    let mut rng = Rng::new(7);
    for &np in &[16usize, 64, 256, 1024, 4096] {
        let mut cov = Cover::new([0, 1, 2, 3, 4, 5, 6, 7, 8]);
        for _ in 0..np {
            let f = rng.fill();
            let mask = (rng.next() as u16) & 0x1ff;
            let mask = if mask == 0 { 1 } else { mask };
            cov.pats.push(Pat { mask, val: f });
        }
        cov.rebuild();
        let probes: Vec<Fill> = (0..20_000).map(|_| rng.fill()).collect();
        let t = Instant::now();
        let mut hit = 0u64;
        for p in probes.iter() {
            if cov.covered(p) {
                hit += 1;
            }
        }
        let el = t.elapsed().as_nanos() as f64 / probes.len() as f64;
        println!("  {np:5} patterns: {el:7.1} ns/test   ({hit} of {} covered)", probes.len());
    }
}

fn mode_audit(args: &Args) {
    let path = format!("{}/results-{}-of-{}.log", args.out, args.shard, args.shards);
    let fp = fingerprint(args);
    let (r, _) = resume(&path, &fp, false);
    let residue = read_list(&args.residue);
    let mut total = ApartCounts::default();
    let mut bad = 0usize;
    for (i, c) in r.done.iter() {
        total.add(c);
        // `covered + no`, not `no`: a covered filling is NO by a replayed
        // pattern and is counted in `covered` alone.  See `ApartCounts::check`.
        if c.covered + c.tested != 9u64.pow(9)
            || c.covered + c.no + c.yes + c.und() != 9u64.pow(9)
        {
            println!("apart part {i}: the counts do not add up to 9^9");
            bad += 1;
        }
        // the recorded patterns must cover at least the recorded `covered`
        if let Some(ps) = r.pats.get(i) {
            let c2 = naive_covered_count(ps);
            if c2 < c.covered {
                println!(
                    "apart part {i}: the recorded patterns cover {c2}, but the record claims \
                     {} fillings were skipped",
                    c.covered
                );
                bad += 1;
            }
        }
    }
    // This shard's share, by the same rule `run_sweep` shards with -- not the
    // whole residue.  Passing `residue.len()` here made `audit` of a one-part
    // shard announce `537 of 537 apart parts were not finished', which is a
    // frightening thing to read about a shard that holds one apart part.
    let nmine = (0..residue.len())
        .filter(|i| (*i as u64) % args.shards == args.shard)
        .count();
    println!("records: {} apart parts of {} in this shard", r.done.len(), nmine);
    println!("audit   : {} ok, {} failed", r.audit_ok, r.audit_fail);
    print_summary(args, &total, &r, nmine, Duration::from_secs(0));
    if bad > 0 {
        println!("{bad} apart part(s) FAILED the re-check");
        std::process::exit(1);
    }
}

fn mode_certs(args: &Args) {
    let path = format!("{}/results-{}-of-{}.log", args.out, args.shard, args.shards);
    let fp = fingerprint(args);
    let (r, _) = resume(&path, &fp, false);
    // Certificates from apart parts that did not finish are emitted too: each
    // one is a self-contained execution, and whether it replays does not
    // depend on whether the sweep of its apart part ran to the end.
    let all: Vec<&(usize, String, String)> =
        r.certs.iter().chain(r.certs_partial.iter()).collect();
    println!("[");
    for (k, (_, _what, j)) in all.iter().enumerate() {
        println!("{}{}", j, if k + 1 == all.len() { "" } else { "," });
    }
    println!("]");
    eprintln!(
        "{} certificates ({} of them against an algorithm this program reports NO WITHOUT \
         running a checker on it; {} from apart parts that did not finish).\nValidate with: \
         python3 scripts/check_certificate_n.py <file> --light {:?}",
        all.len(),
        all.iter().filter(|c| c.1 == "covered").count(),
        r.certs_partial.len(),
        args.opts.light
    );
}

/// An independent count of the fillings a pattern set covers: plain
/// `Pat::matches`, natural slot order, no bitsets.  Used by `audit` and by
/// `--selftest` as a differential test of `Cover`.
fn naive_covered_count(pats: &[Pat]) -> u64 {
    /// does `p` agree with the prefix `f[..d]` on every slot it fixes there?
    fn alive(p: &Pat, f: &Fill, d: usize) -> bool {
        for s in 0..d {
            if p.mask & (1 << s) != 0 && p.val[s] != f[s] {
                return false;
            }
        }
        true
    }
    fn rec(pats: &[Pat], f: &mut Fill, d: usize) -> u64 {
        let mut any = false;
        for p in pats.iter() {
            if !alive(p, f, d) {
                continue;
            }
            if (p.mask as u32) >> d == 0 {
                return 9u64.pow(9 - d as u32); // the whole subtree is covered
            }
            any = true;
        }
        if !any || d == 9 {
            return 0; // nothing below can be covered
        }
        let mut t = 0;
        for v in 0..9u8 {
            f[d] = v;
            t += rec(pats, f, d + 1);
        }
        t
    }
    let mut f = [0u8; 9];
    rec(pats, &mut f, 0)
}
// ------------------------------------------------------------------ census
//
// The sweep's cost is not set by the refutations -- a pattern covers millions
// of those -- but by the fillings NO pattern can ever cover: the ones that come
// out YES or UNDECIDED, each of which costs a checker run of its own.  How many
// of those there are is therefore THE number that sizes the job, and it is a
// property of the residue, which is the hard population.
//
// `census` estimates it the only way that is not biased: uniform random
// fillings of each apart part, which gives an unbiased estimate of the fraction
// with no coverage, and its binomial standard error.  `probe` then measures the
// walk itself on a few apart parts and the two are compared.

fn mode_census(args: &Args, threads: usize) {
    let n = args.colors;
    let residue = read_list(&args.residue);
    let picks: Vec<usize> = if !args.parts.is_empty() {
        args.parts.clone()
    } else {
        let k = args.nparts.max(2).min(residue.len());
        (0..k).map(|j| j * residue.len() / k).collect()
    };
    println!(
        "census: {} fillings drawn uniformly from each of {} residue apart parts \
         ({} in all), budgets {:?}",
        args.bench_n,
        picks.len(),
        args.bench_n * picks.len(),
        &args.opts.budgets[..args.opts.nbudgets]
    );
    println!("the leaf pipeline is fast_check first, then the lasso search; both are timed");
    println!();
    println!(
        "{:>5}  {:>6} {:>5} {:>5} {:>5}   {:>8} {:>9} {:>8}  {:>5}  {:>6}",
        "apart", "NO", "YES", "und", "cut", "ms/fast", "ms/decNO", "ms/decU", "slots", "open%"
    );
    let next = AtomicUsize::new(0);
    #[derive(Default, Clone, Copy)]
    struct Row {
        #[allow(dead_code)]
        idx: usize,
        no: u64,
        yes: u64,
        und: u64,
        cut: u64,
        us_fast: u64,
        us_dec_no: u64,
        us_dec_open: u64,
        slots: u64,
        nslots: u64,
        /// `us_dec_open` split by what ended the search: a graph that was
        /// EXHAUSTED (cheap, and the only one that says anything) against a
        /// budget that RAN OUT (expensive, and says nothing).  Blending these
        /// is how the headline rate came to be dominated by work that yields
        /// no information.
        us_dec_exh: u64,
        us_dec_cut: u64,
        /// certified by `src/bin/fast_check.rs` as it stands but NOT by the
        /// flight-aware repair.  Every one of these is an algorithm that
        /// checker would have called a solution and this one does not.
        plain_only: u64,
    }
    let rows: Mutex<Vec<Row>> = Mutex::new(Vec::new());
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut sr = mk_search(n, &args.opts);
                let mut ck = over::Checker::with(n, args.opts.light, true);
                let mut plain = over::Checker::with(n, args.opts.light, false);
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= picks.len() {
                        break;
                    }
                    let i = picks[k];
                    let apart = apart_of(&residue[i], n).expect("class-L code");
                    let mut rng = Rng::new(0x_CE_5_u64 ^ (i as u64) << 8);
                    let mut r = Row { idx: i, ..Row::default() };
                    for _ in 0..args.bench_n {
                        let f = rng.fill();
                        let a = algo_of(&apart, &f, n);
                        let t = Instant::now();
                        let certified = ck.check(&a);
                        r.us_fast += t.elapsed().as_micros() as u64;
                        if !certified && plain.check(&a) {
                            r.plain_only += 1;
                        }
                        if certified {
                            r.yes += 1;
                            // how many co-located rules the over-approximating
                            // model can reach at all: the measurement that says
                            // whether a SECOND covering mechanism, over the
                            // whole reachable graph rather than one execution,
                            // could ever collapse the uncoverable population
                            r.slots += ck.coloc_slots(&a).count_ones() as u64;
                            r.nslots += 1;
                            continue;
                        }
                        let t = Instant::now();
                        let out = decide(&mut sr, &a, &args.opts);
                        let d = t.elapsed().as_micros() as u64;
                        if out.verdict == Verdict::Livelock {
                            r.no += 1;
                            r.us_dec_no += d;
                        } else {
                            r.us_dec_open += d;
                            r.slots += ck.coloc_slots(&a).count_ones() as u64;
                            r.nslots += 1;
                            // These two cost ORDERS OF MAGNITUDE differently and
                            // only one of them is a statement about the
                            // algorithm, so they are never averaged together.
                            if out.mark == Mark::Exh || out.mark == Mark::RExh {
                                r.und += 1;
                                r.us_dec_exh += d;
                            } else {
                                r.cut += 1;
                                r.us_dec_cut += d;
                            }
                        }
                    }
                    let open = r.yes + r.und + r.cut;
                    println!(
                        "{:>5}  {:>6} {:>5} {:>5} {:>5}   {:>8.3} {:>9.3} {:>8.3}  {:>5.1}  {:>5.2}%",
                        i,
                        r.no,
                        r.yes,
                        r.und,
                        r.cut,
                        r.us_fast as f64 / args.bench_n as f64 / 1000.0,
                        r.us_dec_no as f64 / r.no.max(1) as f64 / 1000.0,
                        r.us_dec_open as f64 / (r.und + r.cut).max(1) as f64 / 1000.0,
                        r.slots as f64 / r.nslots.max(1) as f64,
                        100.0 * open as f64 / args.bench_n as f64
                    );
                    std::io::stdout().flush().ok();
                    rows.lock().unwrap().push(r);
                }
            });
        }
    });
    let v = rows.into_inner().unwrap();
    let m = args.bench_n as u64;
    let draws = m * v.len() as u64;
    let (mut tno, mut tyes, mut tund, mut tcut) = (0u64, 0u64, 0u64, 0u64);
    let (mut ufast, mut udno, mut udopen, mut slots, mut nslots) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut udexh, mut udcut) = (0u64, 0u64);
    let mut plain_only = 0u64;
    for r in v.iter() {
        plain_only += r.plain_only;
        tno += r.no;
        tyes += r.yes;
        tund += r.und;
        tcut += r.cut;
        ufast += r.us_fast;
        udno += r.us_dec_no;
        udopen += r.us_dec_open;
        udexh += r.us_dec_exh;
        udcut += r.us_dec_cut;
        slots += r.slots;
        nslots += r.nslots;
    }
    let open = tyes + tund + tcut;
    let p = open as f64 / draws as f64;
    let se = (p * (1.0 - p) / draws as f64).sqrt();
    let space = 387_420_489.0f64;
    let mut fr: Vec<f64> = v
        .iter()
        .map(|r| (r.yes + r.und + r.cut) as f64 / m as f64)
        .collect();
    fr.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = fr[fr.len() / 2];
    let p90 = fr[(fr.len() * 9) / 10];
    println!();
    println!("================= census =================");
    println!("draws                        : {draws} over {} apart parts", v.len());
    println!("NO                           : {tno}");
    println!("YES                          : {tyes}");
    println!("UNDECIDED, the checker looked: {tund}");
    println!("UNDECIDED, the budget ran out: {tcut}");
    println!(
        "fillings no pattern can cover: {open} of {draws} = {:.3}% +- {:.3}% (1 s.e.)",
        100.0 * p,
        100.0 * se
    );
    println!(
        "   per apart part: min {:.2}%  median {:.2}%  p90 {:.2}%  max {:.2}%",
        100.0 * fr[0],
        100.0 * med,
        100.0 * p90,
        100.0 * fr[fr.len() - 1]
    );
    println!();
    println!(
        "rates: fast_check {:.3} ms/filling | lasso search {:.3} ms on a refuted filling, \
         {:.3} ms on an undecided one",
        ufast as f64 / draws as f64 / 1000.0,
        udno as f64 / tno.max(1) as f64 / 1000.0,
        udopen as f64 / (tund + tcut).max(1) as f64 / 1000.0
    );
    println!(
        "   and that last figure is a BLEND of two populations that differ by {:.0}x:\n   \
         {:>6} exhausted (`exh': the checker looked)      {:>9.3} ms each -> {:.1}% of the time\n   \
         {:>6} cut off   (`trunc'/`cap': budget ran out)  {:>9.3} ms each -> {:.1}% of the time",
        (udcut as f64 / tcut.max(1) as f64) / (udexh as f64 / tund.max(1) as f64).max(1.0),
        tund,
        udexh as f64 / tund.max(1) as f64 / 1000.0,
        100.0 * udexh as f64 / udopen.max(1) as f64,
        tcut,
        udcut as f64 / tcut.max(1) as f64 / 1000.0,
        100.0 * udcut as f64 / udopen.max(1) as f64
    );
    println!(
        "   The cut-off ones are {:.0}% of the undecided fillings but {:.0}% of the time spent on\n   \
         them, and a `trunc' is NOT evidence about the algorithm -- it is the budget running\n   \
         out.  So most of the projected cost below buys no information.  Lowering --budgets\n   \
         makes the campaign much cheaper and moves fillings from `exh' to `trunc'; raising it\n   \
         does the reverse at a steep price.  Neither changes a YES or a NO.",
        100.0 * tcut as f64 / (tund + tcut).max(1) as f64,
        100.0 * udcut as f64 / udopen.max(1) as f64
    );
    println!(
        "co-located rules the over-approximating model reaches, on an uncoverable filling: \
         {:.2} of 9",
        slots as f64 / nslots.max(1) as f64
    );
    println!(
        "certified by `src/bin/fast_check.rs` but not by the flight-aware repair: {plain_only} \
         of {draws}\n   ({:.3}% of the space, i.e. about {:.3e} algorithms per apart part that \
         that checker would\n   wrongly call solutions)",
        100.0 * plain_only as f64 / draws as f64,
        space * plain_only as f64 / draws as f64
    );
    // what one uncoverable filling costs under the leaf pipeline as built
    let f_fast = ufast as f64 / draws as f64 / 1e6;
    let f_dec = udopen as f64 / (tund + tcut).max(1) as f64 / 1e6;
    let q_und = (tund + tcut) as f64 / open.max(1) as f64;
    let per_open = f_fast + q_und * f_dec;
    let mean = p * space;
    let hours = mean * per_open * residue.len() as f64 / 3600.0;
    println!();
    println!("================ projection ================");
    println!(
        "uncoverable fillings per apart part : {:.3e}  (mean; median apart part {:.3e})",
        mean,
        med * space
    );
    println!(
        "cost of one of them                 : {:.3} ms = fast_check {:.3} + {:.0}% x lasso {:.3}",
        per_open * 1000.0,
        f_fast * 1000.0,
        100.0 * q_und,
        f_dec * 1000.0
    );
    println!(
        "cost of those, per apart part       : {:.0} core-seconds",
        mean * per_open
    );
    println!(
        "over all {} residue apart parts     : {:.0} core-hours = {:.2} core-years",
        residue.len(),
        hours,
        hours / 8766.0
    );
    println!(
        "   AT THE OCCUPANCY THIS WAS MEASURED AT ({} thread(s)): on {} such cores {:.1} days",
        threads,
        threads,
        hours / 24.0 / threads as f64
    );
    println!();
    println!(
        "The core-hours above are the measured per-filling cost times the count, and that\n\
         cost was measured with {threads} worker thread(s) busy.  Measured here on an idle\n\
         Apple M2 (4 performance + 4 efficiency cores), same fixed workload:\n\
         \n\
         \x20   threads                            1      2      4      8\n\
         \x20   ms/undecided filling, lasso     29.7   30.7   32.7   50.8\n\
         \x20   wall-clock speedup over 1 core  1.00x  1.91x  3.56x  4.29x\n\
         \n\
         Across the four PERFORMANCE cores the per-core cost is nearly flat (+10% from 1 to\n\
         4) and scaling is close to linear, so core-hours do transfer between machines of\n\
         like cores.  What does not transfer is a core count made up of unlike cores: adding\n\
         the four efficiency cores raised the cost of a filling by 55% and bought only 1.2x\n\
         more throughput.  Nor does anything here transfer to a machine whose memory system\n\
         differs, or one that is not idle -- this very table first came out twice as steep\n\
         because an unrelated job of ours was using one core.\n\
         \n\
         So this line reports only the occupancy it measured.  To price a server, run\n\
         `census --threads N' ON that server, idle, with N the occupancy you intend to run.\n\
         `campaign/RESULTS.md' records two projections that were wrong by more than 20x,\n\
         both because a rate measured under one set of conditions was used to price\n\
         another."
    );
    println!();
    println!(
        "This prices the fillings no pattern can cover, which is where the cost is: the\n\
         refuted ones are covered in blocks of millions by one pattern each, and `probe'\n\
         measures what the patterns themselves add.  The per-apart-part fraction ranges over\n\
         more than an order of magnitude, so the spread above, not the standard error, is the\n\
         error bar that matters -- the mean is carried by the few worst apart parts, which is\n\
         also what makes sharding by apart part uneven and worth over-sharding."
    );
}
// ------------------------------------------------------------ decoder inverse

/// Inverse of `Algo::pattern`, used by `--selftest` to check the decoder
/// without reference to any other program.
///
/// It reconstructs the index from the table and *rejects* any table whose
/// forced cells are not the ones the rule forces: the agreement rules
/// `(c, c) -> (c+1 mod n, ToHalf if c = 0 else Stay)` and the colour of every
/// non-successor rule, which clause 3 pins to `c`.  So
/// `index_of(pattern(i)) == Some(i)` for every `i` in range says three things at
/// once: the decoder hits every one of the forced cells correctly, distinct
/// indices give distinct algorithms, and the digits are read in the documented
/// order.  With `pattern_count` that makes it a bijection onto the clause-1-3
/// set.
///
/// Level `Opp` is not inverted here — its opposite-pair clause overwrites cells
/// the earlier loops already wrote, so the inverse is not a digit-by-digit read
/// — and `--selftest` skips it.  The byte-for-byte comparison against
/// `campaign/campaign.rs` (README.md, "Verifying the decoder") covers every
/// level including that one.
fn index_of(a: &Algo, level: Level) -> Option<u64> {
    if level == Level::Opp {
        return None;
    }
    let n = a.n;
    let mut radix: Vec<u64> = Vec::new();
    let mut digit: Vec<u64> = Vec::new();
    for c in 0..n {
        let i = a.idx(true, c, c);
        if a.nc[i] as u32 != (c + 1) % n {
            return None;
        }
        if a.mv[i] as u32 != if c == 0 { M_HALF } else { M_STAY } {
            return None;
        }
        let j = a.idx(true, c, (c + 1) % n);
        radix.push(3 * n as u64);
        digit.push(a.mv[j] as u64 * n as u64 + a.nc[j] as u64);
    }
    for c in 0..n {
        for o in 0..n {
            if o == c || o == (c + 1) % n {
                continue;
            }
            let is_pred = o == (c + n - 1) % n;
            let free = match level {
                Level::Free => true,
                Level::Sub | Level::Opp => is_pred,
                Level::Strict => false,
            };
            let k = a.idx(true, c, o);
            if a.nc[k] as u32 != c {
                return None; // clause 3: every other rule keeps its colour
            }
            if free {
                radix.push(3);
                digit.push(a.mv[k] as u64);
            } else if a.mv[k] as u32 != M_STAY {
                return None;
            }
        }
    }
    let mut v = 0u64;
    for k in (0..radix.len()).rev() {
        v = v.checked_mul(radix[k])?.checked_add(digit[k])?;
    }
    Some(v)
}

// ------------------------------------------------------------------ selftest

/// The three-colour class-L regular-light algorithms `fast_check` certifies.
/// Produced by `target/release/fast_check -L full 3 --light regular search`.
/// The dual checker must refute none of them, and must refute every other
/// algorithm of that space: this is a POSITIVE control, and no checker that
/// simply answers LIVELOCK can pass it.
const YES_3COL_L_REGULAR: &[&str] = &[
    "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_H1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_O1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_S1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_H1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_O1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_S1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_S2_S0_S1_H2_H0_O2_S2_S0",
];

/// The two-colour distance-aware atomic algorithms `fast_check` certifies, one
/// per colour-permutation orbit.  Produced by
/// `target/release/fast_check full 2 --light atomic search`.  Same role: a
/// positive control with an exact expected set.
const YES_2COL_ATOMIC: &[&str] = &[
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_H1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_H1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_H1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_O1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_O1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_O1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_S1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_S1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_H0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_H1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_H1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_O1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_O1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_S1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_S1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_O0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_H1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_H1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_H1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_H1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_O1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_O1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_O1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_S1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_S1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_S1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H0_S0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_H0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_H0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_H0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_O0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_O0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_O0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_S0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_S0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__H1_S0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_H0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_H0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_H0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_H0_O1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_H0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_H0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_O0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_O0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_O0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_O0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_S0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_S0_H1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_S0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_S0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_S0_O1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_S0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_S0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__O0_S0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_H1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_H1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_H1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_H1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_H1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_H1_S1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_S1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_O1_S1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_S1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_S1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_S1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_S1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_H0_S1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_H1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_H1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_H1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_H1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_H1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_O1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_O1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_O1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_O1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_O1_S1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_S1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_S1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_S1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_S1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_O0_S1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_S1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_H1_S1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_S1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_S1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_H0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_H1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_O0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_O1_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_S0_H1_O0_S1_S0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_S1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_H0_H1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_H0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_H0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_H0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_H0_S1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_H0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_O0_H1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_O0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_O0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_O0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_O0_S1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_O0_S1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_S0_H1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_S0_H1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_S0_O1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_S0_O1_O1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_S0_S1_H1_S1_S0_O1_H0",
    "00s_01s_10s_11s_00d_01d_10d_11d__S1_S0_S1_O1_S1_S0_O1_H0",
];


/// Positive control on the light consistency itself.
///
/// Every other safe-light case in the self-test is a zero or a refutation, and
/// an adversary that is too PERMISSIVE refutes at least as much as the real
/// one, so it passes all of them unchanged.  That is precisely the failure
/// mode that costs soundness here: a LIVELOCK is a real refutation only if
/// every read the search takes is a read the real light can produce.  No
/// verdict-based control can catch it, because no algorithm is known to
/// survive safe lights at any palette size, so there is no positive example to
/// test against.
///
/// So this tests the readable set directly, over every (phase, colour, pending
/// colour) the state word can hold, against a reference written from the
/// definitions rather than from `Model::seen_colours`.  It checks three things:
///
///   * the set is exactly what the definition gives, for all three lights;
///   * the window is shut in every phase but EndWrite, and shut at EndWrite
///     when no flip is pending -- so a build that opened it while the robot is
///     idle, moving or in flight is caught;
///   * atomic is contained in regular is contained in safe, pointwise, which
///     is what makes a refutation under one light carry to a weaker one.
fn selftest_lights() -> (usize, usize, usize) {
    let mut checked = 0usize;
    let mut bad = 0usize;
    let mut unsound = 0usize;
    for n in 2..=(MAXCOLORS as u32) {
        let mk = |light: Light| Model {
            capped: std::cell::Cell::new(false),
            n,
            light,
            no_colocated: false,
            flight_mask: 0xff,
            early_exit: true,
        };
        let (ma, mr, ms) = (mk(Light::Atomic), mk(Light::Regular), mk(Light::Safe));
        for ph in 0..5u8 {
            for col in 0..n {
                for ncol in 0..n {
                    let mut st = St { d: 0, v: [0i64; 6] };
                    st.set(1, col, ph, ncol);
                    let read = |m: &Model| -> Vec<u32> {
                        let mut buf = [0u32; MAXCOLORS];
                        let k = m.seen_colours(&st, 1, &mut buf);
                        let mut v = buf[..k].to_vec();
                        v.sort();
                        v.dedup();
                        v
                    };
                    let open = ph == PH_EW && ncol != col;
                    let want_a = vec![col];
                    let want_r = if open {
                        let mut v = vec![col, ncol];
                        v.sort();
                        v
                    } else {
                        vec![col]
                    };
                    let want_s: Vec<u32> = if open { (0..n).collect() } else { vec![col] };
                    let (ga, gr, gs) = (read(&ma), read(&mr), read(&ms));

                    // (1) SOUNDNESS.  Outside the write window the light shows
                    // one colour and a Look must read it.  A build that offers
                    // a choice while the other robot is idle, moving or in
                    // flight is reading something the real light never shows,
                    // and its refutations are worthless.  This is the property
                    // whose violation costs soundness, so it is checked on its
                    // own terms and not merely as a mismatch with (2).
                    checked += 3;
                    if ph != PH_EW
                        && (ga != vec![col] || gr != vec![col] || gs != vec![col])
                    {
                        bad += 1;
                        unsound += 1;
                    }

                    // (2) PINNING.  Inside the window the set is exactly what
                    // the definitions give under the narrow reading documented
                    // on `seen_colours`.  A build that widened it to the
                    // reference Promela model's reading -- window open whenever
                    // the other robot is computing -- would fail here and would
                    // still be sound, so this is a regression test on the
                    // semantics, not a soundness test.
                    checked += 3;
                    if ga != want_a || gr != want_r || gs != want_s {
                        bad += 1;
                    }

                    // (3) atomic subset of regular subset of safe, pointwise
                    checked += 1;
                    if !ga.iter().all(|c| gr.contains(c)) || !gr.iter().all(|c| gs.contains(c)) {
                        bad += 1;
                    }
                }
            }
        }
    }
    (checked, bad, unsound)
}


/// Positive control on the in-flight position reads, the companion of
/// `selftest_lights` and sound for the same reason: a Look must only ever find
/// the other robot somewhere it really is.
///
/// Checks, over every phase and a spread of (position, landing) pairs including
/// degenerate and reversed ones:
///
///   * outside the flight exactly one reading is offered and it is the other
///     robot's own position -- so a build that sampled a segment while the
///     other robot is idle, writing or has already landed (where `land` still
///     holds the previous cycle's value) is caught;
///   * inside the flight every reading offered lies on the segment actually
///     being traversed, endpoints included;
///   * the reading at sample 0 is the take-off point, which is what makes
///     `--flight-keep 0` a restriction of the full adversary rather than a
///     different one.
///
/// The first two are the soundness half -- a Look finding the other robot
/// somewhere it never is -- and they raise the banner.  The third does not: it
/// leaves every reading on the real segment, and only stops `--flight-keep 0`
/// being a restriction, which is a semantics change.
fn selftest_flight() -> (usize, usize, usize) {
    let (mut checked, mut bad, mut unsound) = (0usize, 0usize, 0usize);
    let m = Model {
        capped: std::cell::Cell::new(false),
        n: 3,
        light: Light::Regular,
        no_colocated: false,
        flight_mask: FULL_FLIGHT_MASK,
        early_exit: true,
    };
    let pts: [i64; 6] = [0, 1, 5, 12, -7, 1000];
    for ph in 0..5u8 {
        for &po in pts.iter() {
            for &lo in pts.iter() {
                let mut st = St { d: 0, v: [0i64; 6] };
                st.set(1, 0, ph, 0);
                st.v[3] = po; // pos of robot 1
                st.v[5] = lo; // land of robot 1
                let in_flight = ph == PH_EM && lo != po;
                let (lo12, hi12) = if po <= lo { (12 * po, 12 * lo) } else { (12 * lo, 12 * po) };
                let mut offered = 0usize;
                for si in 0..SAMPLES.len() {
                    checked += 1;
                    match m.observed_pos12(&st, 1, si) {
                        None => {
                            // only legitimate when not in flight and si > 0
                            if in_flight {
                                bad += 1;
                            }
                        }
                        Some(q) => {
                            offered += 1;
                            // The two SOUNDNESS cases: each is a Look finding
                            // the other robot somewhere it never is, so each
                            // raises the banner.
                            if !in_flight && (si != 0 || q != 12 * po) {
                                bad += 1; // a reading off the robot's position
                                unsound += 1;
                            }
                            if q < lo12 || q > hi12 {
                                bad += 1; // a reading off the segment
                                unsound += 1;
                            }
                            // Not a soundness case: the reading is still on the
                            // real segment.  It only stops `--flight-keep 0'
                            // being a restriction of the full adversary and
                            // makes it a different model.
                            if si == 0 && q != 12 * po {
                                bad += 1; // sample 0 is not the take-off point
                            }
                        }
                    }
                }
                checked += 1;
                if offered != if in_flight { SAMPLES.len() } else { 1 } {
                    bad += 1;
                }
            }
        }
    }
    (checked, bad, unsound)
}

/// Is `w` the image of `v` under some strictly increasing affine map
/// `x |-> a*x + b`, `a > 0`?  Exact: anchored at each vector's own minimum and
/// decided by cross-multiplication in `i128`, so there is no division, no
/// float, and no reliance on the arithmetic being tested.
///
/// The relation is symmetric (a positive affine map is invertible), so it is
/// also the test for "`v` and `w` are the same configuration up to the
/// symmetry", which is what `selftest_quotient` uses it for in both
/// directions.
fn affine_image(v: &[i64; 6], w: &[i64; 6]) -> bool {
    let lv = *v.iter().min().unwrap();
    let lw = *w.iter().min().unwrap();
    let mut piv = None;
    for i in 0..6 {
        // `a > 0` forces the zero patterns to agree: the minimum of one maps
        // to the minimum of the other, and nothing else does.
        if ((v[i] - lv) == 0) != ((w[i] - lw) == 0) {
            return false;
        }
        if v[i] != lv {
            piv = Some(i);
        }
    }
    let Some(k) = piv else {
        return true; // `v` constant, and then so is `w`
    };
    let (vk, wk) = ((v[k] - lv) as i128, (w[k] - lw) as i128);
    for i in 0..6 {
        if ((w[i] - lw) as i128) * vk != wk * ((v[i] - lv) as i128) {
            return false;
        }
    }
    true
}

/// Positive control on the state quotient -- the third place this checker can
/// be too permissive, and the only one whose correctness is a mathematical
/// claim rather than a table lookup.
///
/// `normalise` is the ONLY place two distinct configurations are declared
/// identical, and the quotient it induces is where every cycle this program
/// reports is found.  A LIVELOCK is a real refutation only if a cycle of the
/// quotient lifts to an infinite execution of the model, and that needs two
/// things: the representative must denote the configuration it came from, and
/// the symmetry must be a symmetry of the model.  Neither is visible to any
/// verdict here, for exactly the reason `selftest_lights` exists: a coarser
/// quotient refutes at least as much as the real one, so it passes every
/// zero-survivor case and every exact-set case in this suite unchanged.
/// Measured, not assumed -- a build that clamps every normalised coordinate at
/// 6, merging configurations as far apart as (0,1,2,3,4,7) and
/// (0,1,2,3,4,1000), passes the whole of `--selftest full` with zero failures,
/// including `exactly fast_check's 7'.
///
/// So the quotient is checked against its definition, in two halves.
///
/// 1. THE REPRESENTATIVE IS SOUND.  `normalise(v)` must be the image of `v`
///    under a strictly positive affine map.  That one condition is enough by
///    itself, which is why it is the half that carries the banner: if
///    `normalise(v1) == normalise(v2) == w` with `w = a1*v1 + b1` and
///    `w = a2*v2 + b2`, `a1, a2 > 0`, then `v2 = (a1/a2)*v1 + (b1-b2)/a2`, so
///    two configurations can be merged only when they really are the same
///    configuration up to translation and positive scaling, and merging them
///    invents no behaviour.  Every clamp, rounding or lossy merge fails it.
///    It is also checked in the contrapositive, pairwise: two vectors with the
///    same representative must be in the same orbit.
///
/// 2. THE SYMMETRY IS A SYMMETRY OF THE MODEL.  Over real reachable states of
///    real algorithms, under the real full adversary, `succs` must commute
///    with those maps: `phi(s)` and `s` must have the same normalised
///    successors, edge for edge -- same target, same actor, same observed
///    colour, same flight sample -- and `gathered` must agree.  This is what
///    makes the exact arithmetic of the Look arm load-bearing rather than
///    incidental: the midpoint is `12*pos + q` and the far point `2*q` in a
///    frame scaled by 24 precisely so that nothing rounds, and a truncating
///    division there would break the commutation and be caught here.
///
/// Canonical-form hygiene -- minimum 0, gcd 1, idempotence, and equal orbits
/// giving equal representatives -- is checked as well, but separately and
/// WITHOUT the banner, because a different-but-still-affine choice of
/// representative would be a semantics change and not an unsoundness: it
/// splits states that could have been merged, which only makes cycles harder
/// to close.  That is the same separation `selftest_lights` makes, and for the
/// same reason.  The banner here is therefore sufficient AND necessary for the
/// two soundness halves: nothing else in this function raises it.
///
/// Returns `(checked, bad, unsound)`.
fn selftest_quotient() -> (usize, usize, usize) {
    let (mut checked, mut bad, mut unsound) = (0usize, 0usize, 0usize);

    // `a > 0`, `b` of either sign.  Translation alone, scaling alone, and both.
    const MAPS: [(i64, i64); 10] = [
        (1, 0),
        (1, 1),
        (1, -1),
        (1, 1000),
        (1, -999_999),
        (2, 0),
        (3, -7),
        (7, 5),
        (24, 0),
        (97, -1234),
    ];

    // ---- the corpus: hand-picked edge cases, then a deterministic spread --
    let mut corpus: Vec<[i64; 6]> = vec![
        [0, 0, 0, 1, 1, 1],   // the initial configuration
        [0, 0, 0, 0, 0, 0],   // everything at one point
        [5, 5, 5, 5, 5, 5],   // the same, translated
        [-7, -7, -7, 3, 3, 3],
        [0, 2, 4, 6, 8, 10],  // gcd 2
        [0, 3, 6, 9, 12, 15], // gcd 3
        [0, 1, 2, 3, 4, 7],   // the pair a clamp at 6 merges ...
        [0, 1, 2, 3, 4, 8],   // ... with this one
        [0, 1, 2, 3, 4, 1000],
        [12, 0, 24, 36, 6, 18],
        [1, -1, 0, 0, 0, 0],
        [0, 1, 2, 3, 4, COORD_CAP],
        [1, 0, 2, 3, 4, COORD_CAP - 1],
        [-COORD_CAP, COORD_CAP, 0, 0, 0, 0], // wider than the cap
    ];
    let nhand = corpus.len();
    let mut seed = 0x243f_6a88_85a3_08d3u64;
    let mut rnd = move || {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        seed >> 11
    };
    // small: plenty of shared gcds, repeats and collisions
    for _ in 0..3000 {
        let mut v = [0i64; 6];
        for x in v.iter_mut() {
            *x = (rnd() % 97) as i64 - 48;
        }
        corpus.push(v);
    }
    // large, log-uniform up to 2^45, both signs: a quotient that is lossy only
    // far from the origin -- which is the only kind a search at four or five
    // colours would ever meet, and the kind no verdict in this suite can see --
    // has to be caught here or nowhere.  Every magnitude scale gets tested.
    for _ in 0..3000 {
        let mut v = [0i64; 6];
        for x in v.iter_mut() {
            let bits = (rnd() % 46) as u32;
            let mag = (rnd() % (1u64 << bits).max(1)) as i64;
            *x = if rnd() % 2 == 0 { mag } else { -mag };
        }
        corpus.push(v);
    }

    // ---- 1. the representative -------------------------------------------
    for v in corpus.iter() {
        let mut w = *v;
        let ok = normalise(&mut w);
        checked += 1;
        if ok {
            // SOUNDNESS: the representative is the same configuration.
            if !affine_image(v, &w) {
                bad += 1;
                unsound += 1;
            }
            // hygiene: canonical form, and stable under a second application
            let mut w2 = w;
            let ok2 = normalise(&mut w2);
            let mut g = 0i64;
            for x in w.iter() {
                g = gcd(g, *x);
            }
            if !ok2 || w2 != w || *w.iter().min().unwrap() != 0 || (g != 1 && g != 0) {
                bad += 1;
            }
        }
        // hygiene: same orbit, same representative -- and the same verdict on
        // the cap, since the cap is a test on the representative.
        for &(ma, mb) in MAPS.iter() {
            let mut u = [0i64; 6];
            let mut fits = true;
            for i in 0..6 {
                match v[i].checked_mul(ma).and_then(|x| x.checked_add(mb)) {
                    Some(x) => u[i] = x,
                    None => fits = false,
                }
            }
            if !fits {
                continue;
            }
            let mut uw = u;
            let uok = normalise(&mut uw);
            checked += 1;
            if uok != ok || (ok && uw != w) {
                bad += 1;
            }
        }
    }

    // SOUNDNESS, contrapositive: equal representatives only for equal orbits.
    // Quadratic, so over the hand-picked cases and a bounded slice of the
    // spread rather than the whole corpus.
    let pairs: Vec<[i64; 6]> = corpus[..nhand + 260].to_vec();
    for i in 0..pairs.len() {
        let mut a = pairs[i];
        if !normalise(&mut a) {
            continue;
        }
        for j in (i + 1)..pairs.len() {
            let mut c = pairs[j];
            if !normalise(&mut c) {
                continue;
            }
            checked += 1;
            if (a == c) != affine_image(&pairs[i], &pairs[j]) {
                bad += 1;
                // merging two orbits is unsound; splitting one is not
                if a == c {
                    unsound += 1;
                }
            }
        }
    }

    // ---- 2. the symmetry is a symmetry of the model -----------------------
    let mut edges_s: Vec<Edge> = Vec::new();
    let mut edges_t: Vec<Edge> = Vec::new();
    for &(n, light) in &[
        (2u32, Light::Regular),
        (3u32, Light::Safe),
        (3u32, Light::Atomic),
        (4u32, Light::Safe),
        (4u32, Light::Regular),
    ] {
        let space = Algo::pattern_count(n, Level::Free) as u64;
        for k in 0..8u64 {
            let a = Algo::pattern(n, Level::Free, k.wrapping_mul(2_654_435_761) % space);
            let m = Model {
                capped: std::cell::Cell::new(false),
                n,
                light,
                no_colocated: false,
                flight_mask: FULL_FLIGHT_MASK,
                early_exit: true,
            };
            let mut seen: FxMap<St, ()> = FxMap::default();
            let mut queue: std::collections::VecDeque<St> = std::collections::VecDeque::new();
            for s in m.inits() {
                if seen.insert(s, ()).is_none() {
                    queue.push_back(s);
                }
            }
            let mut budget = 300usize;
            while let Some(s) = queue.pop_front() {
                if budget == 0 {
                    break;
                }
                budget -= 1;
                m.capped.set(false);
                m.all_succs(&a, &s, &mut edges_s);
                let cap_s = m.capped.get();
                let g_s = s.gathered();
                for e in edges_s.iter() {
                    if seen.insert(e.to, ()).is_none() {
                        queue.push_back(e.to);
                    }
                }
                let hi = s.v.iter().map(|x| x.abs()).max().unwrap();
                for &(ma, mb) in MAPS.iter() {
                    // keep phi(s) inside the coordinate range the model already
                    // works in, so this tests the symmetry and not i64
                    if ma
                        .checked_mul(hi)
                        .and_then(|x| x.checked_add(mb.abs()))
                        .map_or(true, |x| x > COORD_CAP)
                    {
                        continue;
                    }
                    let mut t = s;
                    for x in t.v.iter_mut() {
                        *x = *x * ma + mb;
                    }
                    checked += 1;
                    if t.gathered() != g_s {
                        bad += 1;
                        unsound += 1;
                    }
                    m.capped.set(false);
                    m.all_succs(&a, &t, &mut edges_t);
                    // a representative-dependent cap drops a successor, which
                    // only removes behaviour: ill-defined, but not unsound
                    if m.capped.get() != cap_s {
                        bad += 1;
                    }
                    if edges_t.len() != edges_s.len() {
                        bad += 1;
                        unsound += 1;
                        continue;
                    }
                    for (x, y) in edges_s.iter().zip(edges_t.iter()) {
                        let (mut wx, mut wy) = (x.to, y.to);
                        let okx = normalise(&mut wx.v);
                        let oky = normalise(&mut wy.v);
                        if okx != oky
                            || wx != wy
                            || x.robot != y.robot
                            || x.is_em != y.is_em
                            || x.seen_col != y.seen_col
                            || x.sample != y.sample
                        {
                            bad += 1;
                            unsound += 1;
                            break;
                        }
                    }
                }
            }
        }
    }

    (checked, bad, unsound)
}


/// Does the fully synchronous run from colours `(ca0, cb0)` ever gather?
///
/// A from-scratch simulation with EXACT positions, written from the model and
/// not from `fsync_livelock`'s closed form: both robots act in every round, so
/// no Look ever falls in a write window or a flight, and a round is just
/// "compute both destinations from the current configuration, then move both".
/// Working at twice the scale each round keeps the midpoint exact, so no
/// rounding can hide or invent a meeting. `i128` is ample: the scale doubles
/// once per round and there are at most `n*n + 1` rounds.
fn fsync_gathers_naive(a: &Algo, ca0: u32, cb0: u32) -> bool {
    let n = a.n;
    let (mut p, mut q): (i128, i128) = (0, 1);
    let (mut ca, mut cb) = (ca0, cb0);
    for _ in 0..(n * n + 1) {
        let (nca, mva) = a.get(false, ca, cb);
        let (ncb, mvb) = a.get(false, cb, ca);
        let da = match mva {
            M_STAY => 2 * p,
            M_HALF => p + q,
            _ => 2 * q,
        };
        let db = match mvb {
            M_STAY => 2 * q,
            M_HALF => p + q,
            _ => 2 * p,
        };
        if da == db {
            return true;
        }
        p = da;
        q = db;
        ca = nca;
        cb = ncb;
    }
    false
}

/// Differential control on `fsync_livelock`, at every palette size.
///
/// This is the control that matters most for a five-colour run, and it was the
/// last one missing. `fsync_livelock` is a closed form -- it decides gathering
/// from the pair of moves alone, never touching a position -- and it settles
/// about 99.8% of the five-colour space, so a five-colour sweep is very nearly
/// that one function's output. None of the other controls can see it: they
/// exercise `seen_colours`, `observed_pos12` and `normalise`, which the
/// synchronous filters never call, and every ground truth in this suite is at
/// two, three or four colours. A build whose closed form was wrong only at
/// `n >= 5` passed the entire suite, reproduced the four-colour sweep to the
/// unit, and refuted every five-colour candidate it was given.
///
/// So the closed form is checked against `fsync_gathers_naive` over every
/// starting colour pair, on algorithms drawn at every palette size from two up
/// to MAXCOLORS, half from the cyclic phase rule and half uniformly at random,
/// since the rule reaches only a thin slice of the space.
fn selftest_fsync(per_n: u64) -> (usize, usize) {
    let (mut checked, mut bad) = (0usize, 0usize);
    let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
    for n in 2..=(MAXCOLORS as u32) {
        // the rule space overflows u64 at the largest palettes, and
        // `Algo::pattern` indexes with u64; fall back to uniform draws there
        let rulespace = Algo::pattern_count(n, Level::Free);
        let rule_ok = rulespace > 0 && rulespace <= u64::MAX as u128;
        let rulespace = if rule_ok { rulespace as u64 } else { 1 };
        for k in 0..per_n {
            let mut next = |lo: u64| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed % lo
            };
            let a = if k % 2 == 0 && rule_ok {
                Algo::pattern(n, Level::Free, next(rulespace))
            } else {
                let mut a = Algo::new(n, true);
                for i in 0..Algo::nrules(n, true) {
                    a.nc[i] = next(n as u64) as u8;
                    a.mv[i] = next(3) as u8;
                }
                a
            };
            let want = (0..n).any(|ca| (0..n).any(|cb| !fsync_gathers_naive(&a, ca, cb)));
            checked += 1;
            if fsync_livelock(&a) != want {
                bad += 1;
            }
        }
    }
    (checked, bad)
}


/// One semi-synchronous round with EXACT positions, at twice the scale.
///
/// `act` is 1 when only `a` is activated, 2 when only `b` is, 3 when both are.
/// An idle robot simply keeps its position. Returns `None` when the round ends
/// with the two robots at the same point, i.e. when it gathers. Written from
/// the model, not from `ssync_edges`: no Look falls in a write window or a
/// flight here, because a robot completes its whole cycle within the round, so
/// a round is exactly "read the current configuration, then move".
fn ssync_round_naive(a: &Algo, ca: u32, cb: u32, act: u8, p: i128, q: i128) -> Option<(i128, i128)> {
    let (_, mva) = a.get(false, ca, cb);
    let (_, mvb) = a.get(false, cb, ca);
    let da = if act & 1 != 0 {
        match mva {
            M_STAY => 2 * p,
            M_HALF => p + q,
            _ => 2 * q,
        }
    } else {
        2 * p
    };
    let db = if act & 2 != 0 {
        match mvb {
            M_STAY => 2 * q,
            M_HALF => p + q,
            _ => 2 * p,
        }
    } else {
        2 * q
    };
    if da == db {
        None
    } else {
        Some((da, db))
    }
}

/// Brute-force fair-cycle test, to check `has_fair_scc` rather than trust it.
///
/// Transitive closure over paths of length at least one, then: some state lies
/// on a cycle whose component carries an internal edge activating `a` and one
/// activating `b`. Cubic in the number of states, which is at most 64.
fn fair_scc_naive(ns: usize, succ: &[[(usize, u8); 3]]) -> bool {
    let mut r = vec![false; ns * ns];
    for u in 0..ns {
        for k in 0..3 {
            let (w, lab) = succ[u][k];
            if lab != 0 {
                r[u * ns + w] = true;
            }
        }
    }
    for k in 0..ns {
        for i in 0..ns {
            if r[i * ns + k] {
                for j in 0..ns {
                    if r[k * ns + j] {
                        r[i * ns + j] = true;
                    }
                }
            }
        }
    }
    for u in 0..ns {
        if !r[u * ns + u] {
            continue;
        }
        let (mut has_a, mut has_b) = (false, false);
        for x in 0..ns {
            if !(r[u * ns + x] && r[x * ns + u]) {
                continue;
            }
            for k in 0..3 {
                let (y, lab) = succ[x][k];
                if lab == 0 || !(r[u * ns + y] && r[y * ns + u]) {
                    continue;
                }
                if lab == 1 || lab == 3 {
                    has_a = true;
                }
                if lab == 2 || lab == 3 {
                    has_b = true;
                }
            }
        }
        if has_a && has_b {
            return true;
        }
    }
    false
}

/// Differential control on `ssync_livelock`, at every palette size.
///
/// The companion of `selftest_fsync`, and for the same reason: the filter is a
/// closed form over colour pairs alone, it settles a large share of any sweep
/// (0.18% at five colours, but 4% at four and 17% at three), and no ground
/// truth in this suite reaches past four colours.
///
/// It rests on three claims, all checked here against `ssync_round_naive` with
/// exact positions, from six starting position pairs including negative and
/// reversed ones:
///
///   * a lone mover gathers exactly when its move is ToOther;
///   * both movers gather exactly on the three listed pairs;
///   * otherwise the robots stay at distinct points -- which is what lets a
///     colour pair stand for a configuration at all. If the verdict depended on
///     the positions, the six pairs would disagree with the one edge label and
///     this would fail.
///
/// The fair-cycle criterion on top is checked against `fair_scc_naive`.
fn selftest_ssync(per_n: u64) -> (usize, usize) {
    let (mut checked, mut bad) = (0usize, 0usize);
    let pts: [(i128, i128); 6] = [(0, 1), (0, 12), (5, -7), (1000, 3), (-4, -9), (7, 8)];
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    for n in 2..=(MAXCOLORS as u32) {
        let rulespace = Algo::pattern_count(n, Level::Free);
        let rule_ok = rulespace > 0 && rulespace <= u64::MAX as u128;
        let rulespace = if rule_ok { rulespace as u64 } else { 1 };
        let ns = (n * n) as usize;
        for k in 0..per_n {
            let mut next = |lo: u64| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed % lo
            };
            let a = if k % 2 == 0 && rule_ok {
                Algo::pattern(n, Level::Free, next(rulespace))
            } else {
                let mut a = Algo::new(n, true);
                for i in 0..Algo::nrules(n, true) {
                    a.nc[i] = next(n as u64) as u8;
                    a.mv[i] = next(3) as u8;
                }
                a
            };
            let e = ssync_edges(&a);
            for ca in 0..n {
                for cb in 0..n {
                    let s = (ca * n + cb) as usize;
                    let (nca, _) = a.get(false, ca, cb);
                    let (ncb, _) = a.get(false, cb, ca);
                    for &act in [3u8, 1u8, 2u8].iter() {
                        let slot = match act {
                            3 => 0,
                            1 => 1,
                            _ => 2,
                        };
                        let (w, lab) = e[s][slot];
                        let wa = if act & 1 != 0 { nca } else { ca };
                        let wb = if act & 2 != 0 { ncb } else { cb };
                        let want_w = (wa * n + wb) as usize;
                        for &(p, q) in pts.iter() {
                            checked += 1;
                            match ssync_round_naive(&a, ca, cb, act, p, q) {
                                None => {
                                    if lab != 0 {
                                        bad += 1;
                                    }
                                }
                                Some((p2, q2)) => {
                                    if lab != act || w != want_w || p2 == q2 {
                                        bad += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            checked += 1;
            if ssync_livelock(&a) != fair_scc_naive(ns, &e) {
                bad += 1;
            }
        }
    }
    (checked, bad)
}

fn selftest_model(full: bool, threads: usize) -> bool {
    let mut ok = true;
    let t_all = Instant::now();
    let mut say = |name: &str, pass: bool| {
        println!("  {:<62} {}", name, if pass { "ok" } else { "FAILED" });
        if !pass {
            ok = false;
        }
    };

    // ---- the exact-FSYNC closed form, which decides most of a large sweep
    {
        let per_n = if full { 20_000 } else { 2_000 };
        let (checked, bad) = selftest_fsync(per_n);
        if bad > 0 {
            println!(
                "  !! the exact-FSYNC filter disagrees with a from-scratch \
                 simulation.  It settles ~99.8% of a five-colour sweep, so \
                 refutations from this build would be WORTHLESS"
            );
        }
        say(
            &format!("exact FSYNC: {checked} algorithms against a from-scratch simulation"),
            bad == 0,
        );
    }

    // ---- the exact-SSYNC closed form, the other one a large sweep leans on
    {
        let per_n = if full { 4_000 } else { 400 };
        let (checked, bad) = selftest_ssync(per_n);
        if bad > 0 {
            println!(
                "  !! the exact-SSYNC filter disagrees with a from-scratch \
                 simulation: refutations from this build would be WORTHLESS"
            );
        }
        say(
            &format!("exact SSYNC: {checked} rounds against a from-scratch simulation"),
            bad == 0,
        );
    }

    // ---- the light consistency itself: the one positive control available
    {
        let (checked, bad, unsound) = selftest_lights();
        if unsound > 0 {
            println!(
                "  !! {unsound} of them let a Look read a colour the light never \
                 shows: refutations from this build would be WORTHLESS"
            );
        }
        say(
            &format!("light consistency: {checked} readable sets against the definitions"),
            bad == 0,
        );
    }

    {
        let (checked, bad, unsound) = selftest_flight();
        if unsound > 0 {
            println!(
                "  !! {unsound} of them let a Look find the other robot somewhere \
                 it never is: refutations from this build would be WORTHLESS"
            );
        }
        say(
            &format!("in-flight reads: {checked} position offers on the real segment"),
            bad == 0,
        );
    }

    // ---- the state quotient: the third place this checker can be too
    // permissive, and the only one that is a mathematical claim
    {
        let (checked, bad, unsound) = selftest_quotient();
        if unsound > 0 {
            println!(
                "  !! {unsound} of them merge configurations that are NOT the same \
                 configuration, or break the symmetry `succs' is quotiented by: \
                 refutations from this build would be WORTHLESS"
            );
        }
        say(
            &format!("state quotient: {checked} affine checks on normalise and succs"),
            bad == 0,
        );
    }

    // ---- the space sizes the campaign plan is built on
    say(
        "space of the cyclic phase rule: 3 col = 19 683",
        Algo::pattern_count(3, Level::Free) == 19_683,
    );
    say(
        "space of the cyclic phase rule: 4 col = 136 048 896",
        Algo::pattern_count(4, Level::Free) == 136_048_896,
    );
    say(
        "space of the cyclic phase rule: 5 col = 10 896 201 253 125",
        Algo::pattern_count(5, Level::Free) == 10_896_201_253_125,
    );

    // ---- the decoder is a bijection onto the clause-1-3 set
    for &n in &[3u32, 4u32] {
        let space = Algo::pattern_count(n, Level::Free) as u64;
        if n == 4 && !full {
            println!("  {:<62} {}", format!("{n} colours: decoder bijection over all {space}"), "skipped (--selftest full)");
            continue;
        }
        let t = Instant::now();
        let bad = AtomicU64::new(u64::MAX);
        let next = AtomicU64::new(0);
        let chunk = 1u64 << 16;
        thread::scope(|sc| {
            for _ in 0..threads {
                sc.spawn(|| loop {
                    let from = next.fetch_add(chunk, Ordering::Relaxed);
                    if from >= space || bad.load(Ordering::Relaxed) != u64::MAX {
                        break;
                    }
                    for i in from..(from + chunk).min(space) {
                        if index_of(&Algo::pattern(n, Level::Free, i), Level::Free) != Some(i) {
                            bad.store(i, Ordering::Relaxed);
                            return;
                        }
                    }
                });
            }
        });
        say(
            &format!("{n} colours: decoder bijection over all {space} indices ({:.1?})", t.elapsed()),
            bad.load(Ordering::Relaxed) == u64::MAX,
        );
    }

    // ---- code strings round-trip, so the survivors file feeds back in
    {
        let mut rt = true;
        for i in [0u64, 1, 12345, 136_048_895] {
            let a = Algo::pattern(4, Level::Free, i);
            let b = Algo::parse(4, true, &a.code()).expect("parse");
            rt &= a.nc == b.nc && a.mv == b.mv;
        }
        for c in [YES_2COL_ATOMIC[0], YES_2COL_ATOMIC[161]] {
            let a = Algo::parse(2, false, c).expect("parse");
            rt &= a.code() == c;
        }
        for c in YES_3COL_L_REGULAR {
            let a = Algo::parse(3, true, c).expect("parse");
            rt &= &a.code() == c;
        }
        say("code strings round-trip through parse and code", rt);
    }

    // ---- named algorithms.  The first two are positive controls for the
    // ASYNC stage; the third is a positive control for the SAFE light model,
    // because it is the same algorithm, refuted only because a safe light lets
    // a Look inside the write window read any colour of the palette.
    let verdict = |code: &str, n: u32, class_l: bool, light: Light, budget: usize| -> Verdict {
        let o = Opts {
            light,
            no_colocated: false,
            budgets: [budget, 0, 0, 0],
            nbudgets: 1,
            final_budget: 0,
            final_mask: 1,
            skip_sync: false,
            skip_async: false,
            skip_bfs: false,
            skip_dfs: false,
            lean_bfs: false,
            flight_mask: FULL_FLIGHT_MASK,
            early_exit: true,
            witness_ceiling: 400_000,
        };
        let mut sr = mk_search(n, &o);
        let a = Algo::parse(n, class_l, code).expect("parse");
        decide(&mut sr, &a, &o).verdict
    };
    let reg3 = "00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0";
    let reg4 = "00_01_02_03_10_11_12_13_20_21_22_23_30_31_32_33__\
                S2_S2_S2_S2_S1_H0_O1_S1_S2_S2_S3_O2_S3_O3_S3_S1";
    say(
        "Regular3 is NOT refuted with regular lights (fast_check certifies it)",
        verdict(reg3, 3, true, Light::Regular, 400_000) == Verdict::Unknown,
    );
    say(
        "Reg4 is NOT refuted with regular lights (fast_check certifies it)",
        verdict(reg4, 4, true, Light::Regular, 400_000) == Verdict::Unknown,
    );
    say(
        "Regular3 IS refuted with safe lights (the safe adversary is stronger)",
        verdict(reg3, 3, true, Light::Safe, 400_000) == Verdict::Livelock,
    );
    say(
        "Reg4 IS refuted with safe lights",
        verdict(reg4, 4, true, Light::Safe, 400_000) == Verdict::Livelock,
    );

    // ---- controls for the two things the ground truths below cannot see.
    //
    // Every ground truth runs at a budget large enough that nothing truncates
    // and against the full adversary, so all of them report `trunc 0 cap 0
    // rexh 0`.  That leaves two whole code paths untested, and a defect lived
    // in each of them:
    //
    //   * a build that turned budget exhaustion into a NO -- exactly the shape
    //     campaign/RESULTS.md §2.5 catalogues -- passed the entire suite, and
    //     then falsely refuted 53 of the first 300 algorithms fast_check
    //     certifies at four colours.  The first control below separates the two:
    //     at a budget of 100 nothing can be decided, so the 162 must all
    //     survive, all marked `trunc`.  A build that says NO on exhaustion
    //     returns 0 survivors here.
    //
    //   * `exh` was awarded to searches run against a restricted adversary,
    //     because the test looked at the flight mask and not at
    //     --no-colocated.  The second and third controls pin both restrictions
    //     to `rexh`; the fourth pins it over a whole space, where the same
    //     defect marked 42 algorithms `exh` of which this program refutes 35
    //     outright once the flag is dropped.
    let decide_all = |codes: &[&str], n: u32, class_l: bool, o: &Opts| -> Counts {
        let mut sr = mk_search(n, o);
        let mut c = Counts::default();
        for code in codes {
            let a = Algo::parse(n, class_l, code).expect("parse");
            c.scanned += 1;
            let out = decide(&mut sr, &a, o);
            c.record(&out);
        }
        c
    };
    let base = Opts {
        light: Light::Atomic,
        no_colocated: false,
        budgets: [100, 0, 0, 0],
        nbudgets: 1,
        final_budget: 0,
        final_mask: 1,
        skip_sync: true,
        skip_async: false,
        skip_bfs: false,
        skip_dfs: false,
        lean_bfs: false,
        flight_mask: FULL_FLIGHT_MASK,
        early_exit: true,
        witness_ceiling: 400_000,
    };
    {
        // --skip-sync as well, so that not even the exact filters can decide
        // one of them: the only honest answer at this budget is "cut off".
        let c = decide_all(YES_2COL_ATOMIC, 2, false, &base);
        let pass = c.survivors() == 162 && c.trunc == 162 && c.refuted() == 0;
        say(
            "budget 100 cannot refute: the 162 all survive, all `trunc`",
            pass,
        );
        if !pass {
            println!(
                "      NO {} | survivors {} (exh {} rexh {} trunc {} cap {})  \
                 -- a build that answers NO when the budget runs out fails here",
                c.refuted(), c.survivors(), c.exh, c.rexh, c.trunc, c.cap
            );
        }
    }
    {
        let o = Opts {
            light: Light::Regular,
            budgets: [400_000, 0, 0, 0],
            skip_sync: false,
            flight_mask: 1,
            ..base
        };
        let c = decide_all(YES_3COL_L_REGULAR, 3, true, &o);
        let pass = c.survivors() == 7 && c.rexh == 7 && c.exh == 0;
        say("--flight-keep 0 exhausts a SUBGRAPH: the 7 are `rexh`, not `exh`", pass);
        if !pass {
            println!(
                "      survivors {} (exh {} rexh {} trunc {} cap {})",
                c.survivors(), c.exh, c.rexh, c.trunc, c.cap
            );
        }
    }
    {
        let o = Opts {
            light: Light::Regular,
            budgets: [400_000, 0, 0, 0],
            skip_sync: false,
            no_colocated: true,
            ..base
        };
        let c = decide_all(YES_3COL_L_REGULAR, 3, true, &o);
        let pass = c.survivors() == 7 && c.rexh == 7 && c.exh == 0;
        say("--no-colocated exhausts a SUBGRAPH too: `rexh`, not `exh`", pass);
        if !pass {
            println!(
                "      survivors {} (exh {} rexh {} trunc {} cap {})",
                c.survivors(), c.exh, c.rexh, c.trunc, c.cap
            );
        }
    }
    {
        // Over the whole three-colour rule space, so the claim is not about a
        // hand-picked seven.  --no-colocated lets more algorithms survive than
        // the full adversary does, and not one of them may be called `exh`.
        let o = Opts {
            light: Light::Regular,
            budgets: [20_000, 0, 0, 0],
            nbudgets: 1,
            skip_sync: false,
            no_colocated: true,
            ..base
        };
        let t = Instant::now();
        let (c, surv) = sweep_all(&Source::Pattern { n: 3, level: Level::Free }, &o, threads);
        // Some of these are `rexh` and the rest are cut off; the claim is that
        // not one is `exh`, and that some really did exhaust their (restricted)
        // graph, so the marker is being exercised and not merely absent.
        let pass = c.exh == 0 && c.rexh > 0 && c.survivors() == surv.len() as u64;
        say(
            &format!(
                "3 col rule space, --no-colocated: {} survivors, 0 of them `exh` ({:.1?})",
                surv.len(),
                t.elapsed()
            ),
            pass,
        );
        if !pass {
            println!(
                "      survivors {} (exh {} rexh {} trunc {} cap {})  \
                 -- a restricted adversary can never earn `exh`",
                c.survivors(), c.exh, c.rexh, c.trunc, c.cap
            );
        }
    }

    // ---- the ground truths, from proof/DUAL_CHECKER.md §7.1
    let o = Opts {
        light: Light::Regular,
        no_colocated: false,
        budgets: [20_000, 400_000, 0, 0],
        nbudgets: 2,
        final_budget: 50_000,
        final_mask: 1,
        skip_sync: false,
        skip_async: false,
        skip_bfs: false,
        skip_dfs: false,
        lean_bfs: false,
        flight_mask: FULL_FLIGHT_MASK,
        early_exit: true,
        witness_ceiling: 400_000,
    };

    let mut gt = |name: &str, src: Source, light: Light, expect: Option<&[&str]>, expect_considered: u64| {
        let t = Instant::now();
        let oo = Opts { light, ..o };
        let (c, surv) = sweep_all(&src, &oo, threads);
        let mut want: Vec<String> = expect.unwrap_or(&[]).iter().map(|s| s.to_string()).collect();
        want.sort();
        let pass = surv == want && c.considered == expect_considered;
        println!(
            "  {:<62} {}",
            format!("{name} ({:.1?})", t.elapsed()),
            if pass { "ok" } else { "FAILED" }
        );
        println!(
            "      considered {} (want {}) | NO: fsync {} ssync {} dfs {} bfs {} keep {} \
             | survivors {} (want {}) exh {} rexh {} trunc {} cap {}",
            c.considered, expect_considered, c.fsync, c.ssync, c.dfs, c.bfs, c.keep,
            surv.len(), want.len(), c.exh, c.rexh, c.trunc, c.cap
        );
        if !pass {
            ok = false;
            for s in surv.iter().filter(|s| !want.contains(s)).take(5) {
                println!("      unexpected survivor: {s}");
            }
            for s in want.iter().filter(|s| !surv.contains(s)).take(5) {
                println!("      missing survivor   : {s}");
            }
        }
    };

    gt(
        "2 colours, distance-aware, regular: 0 survivors of 1 679 616",
        Source::Digits { n: 2, class_l: false, canonical: false },
        Light::Regular,
        None,
        1_679_616,
    );
    gt(
        "2 colours, distance-aware, safe: 0 survivors of 1 679 616",
        Source::Digits { n: 2, class_l: false, canonical: false },
        Light::Safe,
        None,
        1_679_616,
    );
    gt(
        "2 colours, distance-aware, atomic: exactly fast_check's 162",
        Source::Digits { n: 2, class_l: false, canonical: true },
        Light::Atomic,
        Some(YES_2COL_ATOMIC),
        840_456,
    );

    if full {
        gt(
            "3 colours, class L, regular: exactly fast_check's 7",
            Source::Digits { n: 3, class_l: true, canonical: true },
            Light::Regular,
            Some(YES_3COL_L_REGULAR),
            64_580_166,
        );
        gt(
            "3 colours, class L, safe: 0 survivors of 64 580 166",
            Source::Digits { n: 3, class_l: true, canonical: true },
            Light::Safe,
            None,
            64_580_166,
        );
    } else {
        println!("  {:<62} {}", "3 colours, class L, regular and safe", "skipped (--selftest full)");
    }

    println!("\n  total {:.1?}", t_all.elapsed());
    println!(
        "\n  Two of these are positive controls with an exact expected set (the 162\n\
         \x20 and the 7): a checker that simply answered LIVELOCK would fail them.  The\n\
         \x20 rest are zeros, which such a checker would pass, so they are not evidence\n\
         \x20 on their own.\n\
         \n\
         \x20 Four more are controls rather than ground truths, because no ground truth\n\
         \x20 here ever truncates or restricts the adversary and so none of them can see\n\
         \x20 the two defects that did occur.  `budget 100 cannot refute' fails any build\n\
         \x20 that answers NO when the state budget runs out; the three `rexh' cases fail\n\
         \x20 any build that awards `exh' to a search run against a restricted adversary.\n\
         \x20 Both mutants were built, and both fail this quick pass.\n\
         \n\
         \x20 The first three lines are the controls that are not verdicts, and\n\
         \x20 for the safe-light path they are the only controls that can be.\n\
         \x20 No algorithm is known to survive safe lights at any palette size,\n\
         \x20 so there is no positive example to test a verdict against, and\n\
         \x20 the two ways this checker loses soundness -- an adversary that is\n\
         \x20 too permissive, and a state quotient that is too coarse -- both\n\
         \x20 refute at least as much as the real thing.  They would pass every\n\
         \x20 other case below unchanged.  So the readable colours, the readable\n\
         \x20 positions and the quotient are each checked against their own\n\
         \x20 definition rather than against a verdict, and each separates a\n\
         \x20 failure that costs soundness (banner) from one that is only a\n\
         \x20 semantics change (no banner).\n\
         \n\
         \x20 Eleven mutants were built against these three lines and all\n\
         \x20 eleven are caught, where all eleven pass the self-test this\n\
         \x20 program had before the three controls existed -- including a\n\
         \x20 quotient that clamps every coordinate at 6, which passes even\n\
         \x20 `--selftest full'.  Two of the eleven are sound-but-different and\n\
         \x20 are correctly reported without the banner: the wider Promela\n\
         \x20 write window, and a quotient that doubles every representative.\n\
         \n\
         \x20 A banner means the build is unsound.  The absence of one does NOT\n\
         \x20 mean a failure is harmless: it means this suite could not tell.\n\
         \x20 Any FAILED line is a reason not to launch."
    );
    ok
}

// ------------------------------------------------------- the cover selftest
//
// `selftest_model` above checks the two models: the readable colours, the
// readable positions, the affine quotient, the exact FSYNC and SSYNC filters,
// and the verdicts of both checkers against exact expected sets.  What follows
// checks the thing that is new here, which is the only part of this program
// whose failure would be silent: the claim that a refutation of one filling is
// a refutation of every filling that agrees with it on the co-located rules it
// read.

/// Three of the 537, embedded so the selftest does not depend on a file.
/// Lines 1, 269 and 537 of `residue-3col-regular.txt`.
const RESIDUE_SAMPLE: &[&str] = &[
    "00_01_02_10_11_12_20_21_22__H1_O0_S0_O2_H2_O1_O2_O0_H0",
    "00_01_02_10_11_12_20_21_22__S1_O2_S1_O1_H2_O1_S2_S2_O0",
    "00_01_02_10_11_12_20_21_22__S1_S2_S1_S1_H2_S1_S2_O0_O0",
];

/// The algorithm `scripts/cover_prototype.py` turned up: `fast_check` fails it,
/// `lasso_check` does not refute it at 51 200 000 states or under
/// `--flight-keep 0`, and it must come out UNDECIDED here.  A build that
/// reported it NO would be refuting something it cannot refute; a build that
/// reported it YES would be certifying something fast_check does not certify.
/// The witness that `src/bin/fast_check.rs` is NOT an over-approximation for a
/// distance-aware algorithm.  `lasso_check` refutes it with a 60-event lasso
/// that `scripts/check_certificate_n.py` validates from first principles -- and
/// `fast_check` as it stands reports PASS on it.  Its co-located Look observes
/// the other robot at 3/4 while that robot is actually at 1/2 and flying to 1,
/// which `fast_check` cannot represent: it reads the rule table off the
/// distance between the ACTUAL positions.
///
/// `mod over`'s `flight_aware` repair offers both tables while the other robot
/// is in flight.  The control below requires the plain checker to certify this
/// algorithm and the repaired one not to: without the first half the repair
/// might be unnecessary, without the second it might not work.
const FAST_CHECK_HOLE: &str = "00s_01s_02s_10s_11s_12s_20s_21s_22s_00d_01d_02d_10d_11d_12d_20d_21d_22d__O1_S0_O0_O0_O1_H1_S2_O2_O2_S1_O0_S0_S1_H2_S1_S1_O0_H0";

const UNDECIDED_WITNESS: &str = "00s_01s_02s_10s_11s_12s_20s_21s_22s_00d_01d_02d_10d_11d_12d_20d_21d_22d__S0_S0_S0_S1_S0_H1_S2_S0_H1_H1_O0_S0_O2_H2_O1_O2_O0_H0";

fn selftest_cover(threads: usize, full: bool, residue: &str, certified: &str) -> bool {
    let _ = threads;
    let mut ok = true;
    let n = 3u32;
    let mut say = |name: &str, pass: bool| {
        println!("  {:<62} {}", name, if pass { "ok" } else { "FAILED" });
        if !pass {
            ok = false;
        }
    };
    let o = Opts {
        light: Light::Regular,
        no_colocated: false,
        budgets: [20_000, 400_000, 0, 0],
        nbudgets: 2,
        final_budget: 400_000,
        final_mask: 1,
        skip_sync: false,
        skip_async: false,
        skip_bfs: false,
        skip_dfs: false,
        lean_bfs: false,
        flight_mask: FULL_FLIGHT_MASK,
        early_exit: true,
        witness_ceiling: 400_000,
    };

    // ---- the coding of a distance-aware algorithm as apart part + filling
    {
        let mut rng = Rng::new(11);
        let mut good = true;
        for _ in 0..2000 {
            let ap = rng.fill();
            let fi = rng.fill();
            let a = algo_of(&ap, &fi, n);
            good &= fill_of(&a) == fi;
            let b = Algo::parse(n, false, &a.code()).expect("parse");
            good &= a.nc == b.nc && a.mv == b.mv;
            // and the apart half really is the class-L code's rules
            let cl = Algo::from_digits(n, true, &ap.iter().map(|&d| d as u32).collect::<Vec<_>>());
            good &= apart_of(&cl.code(), n) == Some(ap);
        }
        say("apart part + filling <-> 18-rule code string, both ways", good);
    }

    // ---- the two data files are where this build will look for them
    //
    // Not a soundness control: a launch control.  The defaults name the files
    // as they sit in the repository, `run.sh` cd's into its own directory
    // before launching, and a server is sent `campaign-cover/` alone -- so a
    // build whose path resolution is wrong aborts on the first mode that reads
    // the residue, after the operator has queued days of work.  This fails
    // here instead, where `run.sh` gates on it.  It also re-checks the
    // containment the sweep itself asserts, since reading both files is what
    // it costs.
    {
        let res = fs::read_to_string(residue).ok();
        let cert = fs::read_to_string(certified).ok();
        let lines = |t: &Option<String>| -> Vec<String> {
            t.iter()
                .flat_map(|s| s.lines())
                .map(|l| l.trim().to_string())
                .filter(|l| !l.is_empty() && !l.starts_with('#'))
                .collect()
        };
        let (rl, cl) = (lines(&res), lines(&cert));
        say(
            &format!("the residue file resolves and parses ({residue}): {} parts", rl.len()),
            !rl.is_empty() && rl.iter().all(|l| apart_of(l, n).is_some()),
        );
        say(
            &format!("the certified file resolves ({}) and all {} are in the residue",
                     certified, cl.len()),
            !cl.is_empty() && cl.iter().all(|c| rl.contains(c)),
        );
    }

    // ---- Cover against a second implementation
    {
        let mut rng = Rng::new(12);
        let mut good = true;
        for _ in 0..200 {
            let np = 1 + (rng.next() % 12) as usize;
            let mut pats = Vec::new();
            for _ in 0..np {
                let mut mask = (rng.next() as u16) & 0x1ff;
                if mask == 0 {
                    mask = 1;
                }
                pats.push(Pat { mask, val: rng.fill() });
            }
            let mut order = [0u8; 9];
            {
                let mut v: Vec<u8> = (0..9u8).collect();
                for k in (1..9).rev() {
                    let j = (rng.next() % (k as u64 + 1)) as usize;
                    v.swap(k, j);
                }
                order.copy_from_slice(&v);
            }
            let mut cov = Cover::new(order);
            for p in pats.iter() {
                cov.push(*p);
            }
            for _ in 0..200 {
                let f = rng.fill();
                good &= cov.covered(&f) == pats.iter().any(|p| p.matches(&f));
            }
        }
        say("Cover's bitsets agree with Pat::matches on 40 000 fillings", good);
    }

    // ---- the walk's accounting, against the independent counter
    {
        let mut rng = Rng::new(13);
        let mut good = true;
        for _ in 0..12 {
            let np = 1 + (rng.next() % 8) as usize;
            let mut pats = Vec::new();
            for _ in 0..np {
                // keep the masks small so the naive counter stays cheap
                let mut mask = (rng.next() as u16) & 0x1ff;
                while mask.count_ones() > 3 {
                    mask &= mask - 1;
                }
                if mask == 0 {
                    mask = 1;
                }
                pats.push(Pat { mask, val: rng.fill() });
            }
            let want = naive_covered_count(&pats);
            // the walk, with a leaf handler that only counts
            let mut order = [0u8; 9];
            {
                let mut v: Vec<u8> = (0..9u8).collect();
                for k in (1..9).rev() {
                    let j = (rng.next() % (k as u64 + 1)) as usize;
                    v.swap(k, j);
                }
                order.copy_from_slice(&v);
            }
            let got = walk_count(&pats, order);
            good &= got == want;
            if got != want {
                println!("      pattern set covers {want}, the walk skipped {got}");
            }
        }
        say("the walk skips exactly the fillings the patterns cover", good);
    }

    // ---- the accounting identity a completed apart part is asserted against.
    //
    // `sweep_apart` calls `ApartCounts::check` only when the apart part ran to
    // the end, and nothing in this file sweeps one to the end: the controls
    // above drive `Cover` and `walk_count` directly, and `probe` runs under
    // `--max-leaves`.  So the identity went unexercised, and it was wrong --
    // it omitted `covered`, which is every filling the mechanism exists to
    // decide.  The FIRST apart part ever swept to completion panicked on it,
    // after the whole walk, inside the worker, losing the record.  A completed
    // sweep is hours, so the shape of its tally is checked here, where it is
    // free.
    {
        let total = 9u64.pow(9);
        let mut good = true;
        let mut rng = Rng::new(0xACC0);
        // the failing half of this control is a deliberate panic; keep its
        // message off the self-test's output
        let hook = std::panic::take_hook();
        std::panic::set_hook(Box::new(|_| {}));
        for _ in 0..200 {
            let yes = rng.next() % 400_000;
            let und_exh = rng.next() % 90_000;
            let und_trunc = rng.next() % 1_000;
            let no = rng.next() % 5_000;
            let tested = no + yes + und_exh + und_trunc;
            let c = ApartCounts {
                covered: total - tested,
                tested,
                no,
                yes,
                und_exh,
                und_trunc,
                ..ApartCounts::default()
            };
            // the shape a real completed apart part has: most fillings covered,
            // a few hundred thousand tested.  `check` panics if it disagrees.
            let r = std::panic::catch_unwind(|| c.check("selftest"));
            good &= r.is_ok();
        }
        // and it must still FAIL on a tally that does not add up, or it is
        // checking nothing
        let bad = ApartCounts { covered: 10, tested: 10, no: 10, ..ApartCounts::default() };
        good &= std::panic::catch_unwind(|| bad.check("selftest")).is_err();
        std::panic::set_hook(hook);
        say("a completed apart part's tally satisfies covered+no+yes+und == 9^9", good);
    }

    // ---- FSYNC and SSYNC never consult a co-located rule, which is what lets
    // a refutation from either carry the empty pattern
    {
        let mut rng = Rng::new(14);
        let mut good = true;
        for _ in 0..20_000 {
            let ap = rng.fill();
            let f1 = rng.fill();
            let f2 = rng.fill();
            let a1 = algo_of(&ap, &f1, n);
            let a2 = algo_of(&ap, &f2, n);
            good &= fsync_livelock(&a1) == fsync_livelock(&a2);
            good &= ssync_livelock(&a1) == ssync_livelock(&a2);
        }
        say(
            "FSYNC and SSYNC verdicts do not move when the co-located rules do",
            good,
        );
    }

    // ---- the one that matters: a pattern really is a refutation of everything
    // it covers
    {
        let mut sr = mk_search(n, &o);
        let (mut tried, mut outside_bad, mut inside_broken, mut inside_tried) = (0, 0, 0, 0);
        let mut replay_bad = 0;
        let per = if full { 60 } else { 20 };
        for code in RESIDUE_SAMPLE {
            let apart = apart_of(code, n).expect("class-L code");
            let mut rng = Rng::new(0xC0FFEE);
            for _ in 0..per {
                let f = rng.fill();
                let a = algo_of(&apart, &f, n);
                let out = decide(&mut sr, &a, &o);
                if out.verdict != Verdict::Livelock {
                    continue;
                }
                let mut cert = None;
                let Some(p) = pattern_of(&a, &o, n, &out, &mut cert) else { continue };
                let Some(c) = cert else { continue };
                // the replay reproduces what `witness` recorded
                match replay_cert(&a, &c, o.light) {
                    Some(r) if r.obs == c.obs && r.coloc == c.coloc && r.closes && r.fair => {}
                    _ => replay_bad += 1,
                }
                // OUTSIDE the pattern: the borrowed certificate must still
                // replay, because the execution never reads those rules
                for _ in 0..8 {
                    let mut g = rng.fill();
                    for s in 0..9 {
                        if p.mask & (1 << s) != 0 {
                            g[s] = p.val[s];
                        }
                    }
                    if g == f {
                        continue;
                    }
                    tried += 1;
                    let a2 = algo_of(&apart, &g, n);
                    match replay_cert(&a2, &c, o.light) {
                        Some(r) if r.obs == c.obs && r.coloc == c.coloc && r.closes && r.fair => {}
                        _ => outside_bad += 1,
                    }
                    // and the checker, run from scratch on that algorithm, must
                    // agree that it is refuted
                    if decide(&mut sr, &a2, &o).verdict != Verdict::Livelock {
                        outside_bad += 1;
                    }
                }
                // INSIDE the pattern: changing a rule the execution DID read
                // must be able to break it, or the control above is vacuous
                for s in 0..9 {
                    if p.mask & (1 << s) == 0 {
                        continue;
                    }
                    for d in 1..9u8 {
                        let mut g = f;
                        g[s] = (g[s] + d) % 9;
                        let a2 = algo_of(&apart, &g, n);
                        inside_tried += 1;
                        match replay_cert(&a2, &c, o.light) {
                            Some(r)
                                if r.obs == c.obs
                                    && r.coloc == c.coloc
                                    && r.closes
                                    && r.fair => {}
                            _ => inside_broken += 1,
                        }
                    }
                }
            }
        }
        say(
            &format!("{tried} covered algorithms replay the borrowed certificate, and the \
                      checker refutes each of them"),
            tried > 0 && outside_bad == 0,
        );
        say(
            &format!("{replay_bad} certificates disagree with their own independent replay"),
            replay_bad == 0,
        );
        say(
            &format!(
                "changing a rule INSIDE the pattern breaks the replay {inside_broken}/{inside_tried} \
                 times (a vacuous pattern would be 0)"
            ),
            inside_tried > 0 && inside_broken > 0,
        );
    }

    // ---- the ground truths
    {
        let mut sr = mk_search(n, &o);
        let mut ck = over::Checker::new(n, Light::Regular);
        let mut good = true;
        for code in YES_3COL_L_REGULAR {
            // as a distance-aware algorithm with the same rules at both
            // distances, which is what a class-L algorithm is
            let ap = apart_of(code, n).expect("class-L");
            let a = algo_of(&ap, &ap, n);
            let yes = ck.check(&a);
            let no = decide(&mut sr, &a, &o).verdict == Verdict::Livelock;
            good &= yes && !no;
        }
        say("the 7 certified algorithms come out YES (and are not refuted)", good);
    }
    {
        let mut sr = mk_search(n, &o);
        let mut ck = over::Checker::new(n, Light::Regular);
        let a = Algo::parse(n, false, UNDECIDED_WITNESS).expect("parse");
        let out = decide(&mut sr, &a, &o);
        let yes = ck.check(&a);
        let pass = out.verdict == Verdict::Unknown && !yes;
        say(
            &format!(
                "the prototype's algorithm comes out UNDECIDED (marker {}), not NO and not YES",
                out.mark.tag()
            ),
            pass,
        );
        if !pass {
            println!(
                "      lasso_check says {:?} at stage {:?}, fast_check says {}",
                out.verdict, out.stage, if yes { "PASS" } else { "fail" }
            );
        }
        // and its apart part is one of the residue
        let ap = fill_of_apart(&a);
        let cl = Algo::from_digits(n, true, &ap.iter().map(|&d| d as u32).collect::<Vec<_>>());
        say(
            "its apart part is the first of the three embedded residue apart parts",
            cl.code() == RESIDUE_SAMPLE[0],
        );
    }

    // ---- the hole in the over-approximating checker, and its repair
    {
        let a = Algo::parse(n, false, FAST_CHECK_HOLE).expect("parse");
        let mut plain = over::Checker::with(n, Light::Regular, false);
        let mut flight = over::Checker::with(n, Light::Regular, true);
        let mut sr = mk_search(n, &o);
        let refuted = decide(&mut sr, &a, &o).verdict == Verdict::Livelock;
        say(
            "lasso_check refutes the witness, fast_check as it stands certifies it",
            refuted && plain.check(&a),
        );
        say(
            "the flight-aware repair does NOT certify it",
            !flight.check(&a),
        );
        // and over a sample: the plain checker contradicts the refuter, the
        // repaired one never does
        let mut sr = mk_search(n, &o);
        let (mut plain_bad, mut flight_bad, mut tried) = (0u64, 0u64, 0u64);
        let per = if full { 400 } else { 150 };
        for code in RESIDUE_SAMPLE {
            let apart = apart_of(code, n).expect("class-L code");
            let mut rng = Rng::new(0xFA57);
            for _ in 0..per {
                let f = rng.fill();
                let a = algo_of(&apart, &f, n);
                if decide(&mut sr, &a, &o).verdict != Verdict::Livelock {
                    continue;
                }
                tried += 1;
                if plain.check(&a) {
                    plain_bad += 1;
                }
                if flight.check(&a) {
                    flight_bad += 1;
                }
            }
        }
        say(
            &format!(
                "over {tried} refuted algorithms: fast_check certifies {plain_bad} of them,                  the repair 0"
            ),
            flight_bad == 0 && plain_bad > 0,
        );
        if flight_bad > 0 {
            println!(
                "      !! {flight_bad} algorithms are both CERTIFIED and REFUTED.  One of the \n\
                 \x20     two checkers in this build is unsound and no verdict it produces \n\
                 \x20     means anything."
            );
        }
    }

    // ---- the over-approximating checker, as a checker
    {
        let mut ck = over::Checker::new(n, Light::Regular);
        let mut ck2 = over::Checker::new(n, Light::Safe);
        let mut plain = over::Checker::with(n, Light::Regular, false);
        let mut good = true;
        let mut same = true;
        for code in YES_3COL_L_REGULAR {
            let a = Algo::parse(n, true, code).expect("parse");
            good &= ck.check(&a);
            good &= over::check_fsync(&a) && over::check_ssync(&a);
            // the same algorithms are NOT certified with safe lights
            good &= !ck2.check(&a);
            // and the repair does not cost them: a class-L algorithm has one
            // rule table, so offering the other changes nothing it can see
            same &= plain.check(&a);
        }
        say("the repaired checker certifies the 7 with regular lights and none with safe", good);
        say("the repair costs the 7 nothing: fast_check certifies them too", same);
    }
    {
        // a negative control with an exact expected set: over the whole
        // three-colour class-L space the over-approximating checker certifies
        // exactly those 7, which no checker that simply answered PASS could do
        if full {
            let t = Instant::now();
            let space = 9u64.pow(9);
            let found: Mutex<Vec<String>> = Mutex::new(Vec::new());
            let next = AtomicU64::new(0);
            let chunk = 1u64 << 16;
            thread::scope(|sc| {
                for _ in 0..threads {
                    sc.spawn(|| {
                        let mut ck = over::Checker::new(n, Light::Regular);
                        let (perms, inv) = permutations(n);
                        let mut digits = vec![0u32; 9];
                        let mut mine = Vec::new();
                        loop {
                            let from = next.fetch_add(chunk, Ordering::Relaxed);
                            if from >= space {
                                break;
                            }
                            for i in from..(from + chunk).min(space) {
                                let mut v = i;
                                for d in digits.iter_mut() {
                                    *d = (v % 9) as u32;
                                    v /= 9;
                                }
                                let a = Algo::from_digits(n, true, &digits);
                                if !a.is_canonical(&perms, &inv) {
                                    continue;
                                }
                                if !over::check_fsync(&a) || !over::check_ssync(&a) {
                                    continue;
                                }
                                if ck.check(&a) {
                                    mine.push(a.code());
                                }
                            }
                        }
                        found.lock().unwrap().extend(mine);
                    });
                }
            });
            let mut f = found.into_inner().unwrap();
            f.sort();
            let mut want: Vec<String> =
                YES_3COL_L_REGULAR.iter().map(|s| s.to_string()).collect();
            want.sort();
            say(
                &format!(
                    "3 col class L, regular: fast_check certifies exactly {} ({:.1?})",
                    f.len(),
                    t.elapsed()
                ),
                f == want,
            );
        } else {
            println!(
                "  {:<62} {}",
                "3 col class L: fast_check certifies exactly the 7", "skipped (--full)"
            );
        }
    }

    println!(
        "\n  The third and fourth lines are the controls the covering mechanism rests on.\n\
        \x20 `covered algorithms replay the borrowed certificate' is the positive one: it\n\
        \x20 builds the algorithm a pattern claims to refute and replays the certificate\n\
        \x20 against it, in exact rationals, from the event list alone -- and then runs the\n\
        \x20 checker on it from scratch and requires the same answer.  An extraction that\n\
        \x20 under-reported one slot fails it.  `changing a rule INSIDE the pattern breaks\n\
        \x20 the replay' is the negative one: without it a build that always reported the\n\
        \x20 empty pattern -- and so declared the whole space NO -- would pass the positive\n\
        \x20 control vacuously.\n\
        \n\
        \x20 UNDECIDED is never evidence that an algorithm works.  Any FAILED line is a\n\
        \x20 reason not to launch."
    );
    ok
}

/// The nine APART digits of a distance-aware algorithm.
fn fill_of_apart(a: &Algo) -> Fill {
    let n = a.n;
    let mut f = [0u8; 9];
    for me in 0..n {
        for ot in 0..n {
            let (nc, mv) = a.get(false, me, ot);
            f[(me * n + ot) as usize] = (mv * n + nc) as u8;
        }
    }
    f
}

/// Walk the 9^9 fillings with the same pruning the sweep uses, counting what it
/// skips, and nothing else.  `--selftest` compares this with
/// `naive_covered_count`, which shares neither the bitsets nor the slot order.
fn walk_count(pats: &[Pat], order: [u8; 9]) -> u64 {
    let mut cov = Cover::new(order);
    for p in pats.iter() {
        cov.push(*p);
    }
    let w = cov.words;
    let mut acc: Vec<Vec<u64>> = (0..=9).map(|_| vec![0u64; w]).collect();
    for x in acc[0].iter_mut() {
        *x = u64::MAX;
    }
    let mut f = [0u8; 9];
    fn rec(
        cov: &Cover,
        acc: &mut Vec<Vec<u64>>,
        f: &mut Fill,
        d: usize,
        skipped: &mut u64,
        tested: &mut u64,
    ) {
        let w = cov.words;
        let mut any = false;
        for k in 0..w {
            if acc[d][k] & cov.done[d * w + k] != 0 {
                *skipped += 9u64.pow(9 - d as u32);
                return;
            }
            any |= acc[d][k] != 0;
        }
        if !any {
            // no pattern can match anywhere below, so the subtree contributes
            // nothing to the coverage.  The sweep itself cannot take this
            // shortcut -- it has to classify each of those fillings -- but the
            // coverage ACCOUNTING is what is under test here.
            *tested += 9u64.pow(9 - d as u32);
            return;
        }
        if d == 9 {
            *tested += 1;
            return;
        }
        let s = cov.order[d] as usize;
        for v in 0..9u8 {
            f[s] = v;
            for k in 0..w {
                acc[d + 1][k] = acc[d][k] & cov.bit[(s * 9 + v as usize) * w + k];
            }
            rec(cov, acc, f, d + 1, skipped, tested);
        }
    }
    let (mut skipped, mut tested) = (0u64, 0u64);
    rec(&cov, &mut acc, &mut f, 0, &mut skipped, &mut tested);
    assert_eq!(skipped + tested, 9u64.pow(9), "the walk lost fillings");
    skipped
}
// ------------------------------------------------------------------ probe
//
// Phase 1 on a few apart parts, run to completion, so that the cost of the
// whole job is projected from measurements of the job and not from a sample of
// something easier.  `campaign/RESULTS.md` records two projections that were
// wrong by more than 20x because a rate measured on an easy population was used
// to price a hard one; the residue IS the hard population, and these are the
// apart parts the sweep will actually run on.

fn mode_probe(args: &Args, threads: usize) {
    let n = args.colors;
    let residue = read_list(&args.residue);
    let picks: Vec<usize> = if !args.parts.is_empty() {
        args.parts.clone()
    } else {
        let k = args.nparts.max(2);
        (0..k).map(|j| j * residue.len() / k).collect()
    };
    println!(
        "probe: {} of the {} residue apart parts, {} thread(s), budgets {:?}, \
         seed-fillings {}, cover-audit {}",
        picks.len(),
        residue.len(),
        threads,
        &args.opts.budgets[..args.opts.nbudgets],
        args.cfg.seed_fillings,
        args.cfg.cover_audit
    );
    println!();
    let next = AtomicUsize::new(0);
    let outs: Mutex<Vec<ApartOut>> = Mutex::new(Vec::new());
    let t0 = Instant::now();
    thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut sr = mk_search(n, &args.opts);
                let mut ck = over::Checker::with(n, args.opts.light, args.flight_aware);
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= picks.len() {
                        break;
                    }
                    let i = picks[k];
                    let r =
                        sweep_apart(i, &residue[i], &args.opts, n, &mut sr, &mut ck, &args.cfg);
                    println!(
                        "apart {i:3} {} {}",
                        if r.complete { "complete  " } else { "INCOMPLETE" },
                        r.code
                    );
                    println!(
                        "   order {:?}  patterns {}  tested {}  covered {}  visits {}  \
                         (patterns weigh {} with overlap)",
                        r.order, r.counts.pats, r.counts.tested, r.counts.covered,
                        r.counts.visits,
                        r.pats.iter().map(|p| p.weight() as u128).sum::<u128>()
                    );
                    println!(
                        "   NO {}  YES {}  UNDECIDED {} = exh {} + rexh {} + trunc {} + cap {}  \
                         (settled {} , no-pattern {})",
                        r.counts.no, r.counts.yes, r.counts.und(), r.counts.und_exh,
                        r.counts.und_rexh, r.counts.und_trunc, r.counts.und_cap,
                        r.counts.settled, r.counts.no_nopattern
                    );
                    println!(
                        "   decide {:.3} ms/filling | witness {:.3} ms/pattern | fast_check \
                         {:.3} ms/filling | wall {:.1}s",
                        r.counts.us_decide as f64 / r.counts.tested.max(1) as f64 / 1000.0,
                        r.counts.us_witness as f64 / r.counts.pats.max(1) as f64 / 1000.0,
                        r.counts.us_fast as f64
                            / (r.counts.yes + r.counts.und()).max(1) as f64
                            / 1000.0,
                        r.counts.us_total as f64 / 1e6
                    );
                    println!(
                        "   cover audit: {} ok, {} failed; inside-pattern mutations broke the \
                         replay {}/{}",
                        r.audit_ok, r.audit_fail, r.audit_inside_broken, r.audit_inside_tried
                    );
                    for (f, m) in r.und.iter().take(4) {
                        let a = algo_of(&apart_of(&r.code, n).unwrap(), f, n);
                        println!("   UNDECIDED {} {}", m.tag(), a.code());
                    }
                    if r.und.len() > 4 {
                        println!("   ... and {} more", r.und.len() - 4);
                    }
                    for f in r.yes.iter().take(4) {
                        let a = algo_of(&apart_of(&r.code, n).unwrap(), f, n);
                        println!("   YES       {}", a.code());
                    }
                    println!();
                    std::io::stdout().flush().ok();
                    outs.lock().unwrap().push(r);
                }
            });
        }
    });
    let v = outs.into_inner().unwrap();
    let mut tot = ApartCounts::default();
    for r in v.iter() {
        tot.add(&r.counts);
    }
    let nparts = v.len().max(1) as f64;
    let core_s: f64 = v.iter().map(|r| r.counts.us_total as f64 / 1e6).sum();
    println!("=================== projection ===================");
    println!(
        "measured over {} apart part(s): {} checker runs, {} patterns, {} YES, {} UNDECIDED",
        v.len(), tot.tested, tot.pats, tot.yes, tot.und()
    );
    println!(
        "per apart part : {:.0} checker runs, {:.0} patterns, {:.1} core-seconds \
         (min {:.1}, max {:.1})",
        tot.tested as f64 / nparts,
        tot.pats as f64 / nparts,
        core_s / nparts,
        v.iter().map(|r| r.counts.us_total as f64 / 1e6).fold(f64::INFINITY, f64::min),
        v.iter().map(|r| r.counts.us_total as f64 / 1e6).fold(0.0, f64::max)
    );
    println!(
        "the two rates  : decide {:.3} ms/filling, witness {:.3} ms/pattern, fast_check \
         {:.3} ms/filling",
        tot.us_decide as f64 / tot.tested.max(1) as f64 / 1000.0,
        tot.us_witness as f64 / tot.pats.max(1) as f64 / 1000.0,
        tot.us_fast as f64 / (tot.yes + tot.und()).max(1) as f64 / 1000.0
    );
    let per = core_s / nparts;
    println!(
        "phase 1 over all {} residue apart parts: {:.0} core-seconds = {:.1} core-hours",
        residue.len(),
        per * residue.len() as f64,
        per * residue.len() as f64 / 3600.0
    );
    println!(
        "   AT THE OCCUPANCY THIS WAS MEASURED AT ({} thread(s)): on {} such cores {:.1} h",
        threads,
        threads,
        per * residue.len() as f64 / 3600.0 / threads as f64
    );
    println!(
        "   (the core-seconds above were measured with {} worker thread(s) busy, and this\n   \
         search is memory-bound, so they do NOT divide by an arbitrary core count -- see the\n   \
         occupancy table under `census'.  To price a server, run this ON that server at the\n   \
         occupancy you intend to run.)",
        threads
    );
    println!(
        "   (wall for the probe itself: {:.1?} on {} thread(s))",
        t0.elapsed(),
        threads
    );
    println!();
    println!(
        "Projected from the residue, which is the population the sweep runs on.  The spread\n\
         between the cheapest and the dearest apart part above is the honest error bar; it\n\
         is not small, and a projection from one apart part would not be a projection."
    );
}

// -------------------------------------------------------------------- main

fn main() {
    let args = parse_args();
    let threads = args.threads;
    match args.mode {
        Mode::Selftest => {
            println!("campaign_cover --selftest   build {}", build_id());
            println!("\n-- the two models (transcribed from lasso_check and fast_check) --");
            let a = selftest_model(args.full_selftest, threads);
            println!("\n-- the covering mechanism (new here) --");
            let b = selftest_cover(threads, args.full_selftest, &args.residue, &args.certified);
            println!();
            if a && b {
                println!("SELFTEST PASSED");
            } else {
                println!("SELFTEST FAILED -- do not launch this build");
                std::process::exit(1);
            }
        }
        Mode::Phase0 => {
            let t = Instant::now();
            let v = run_phase0(&args, threads);
            println!("phase 0 derived {} residue apart parts in {:.1?}", v.len(), t.elapsed());
            if args.shards > 1 {
                println!(
                    "this is shard {}/{} only; the residue is the union over the shards",
                    args.shard, args.shards
                );
            } else if !cross_check(&v, &args.residue) {
                std::process::exit(1);
            }
            let out = format!("{}/residue-derived-{}-of-{}.txt", args.out, args.shard, args.shards);
            fs::write(&out, v.join("\n") + "\n")
                .unwrap_or_else(|e| panic!("{}", format!("writing {out}: {e}")));
            println!("written to {out}");
        }
        Mode::Sweep => run_sweep(&args, threads, None),
        Mode::Probe => mode_probe(&args, threads),
        Mode::Verify => mode_verify(&args),
        Mode::Bench => mode_bench(&args),
        Mode::Census => mode_census(&args, threads),
        Mode::Audit => mode_audit(&args),
        Mode::Certs => mode_certs(&args),
    }
}
