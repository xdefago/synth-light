//! Standalone, dependency-free campaign over the cyclic phase rule, decided by
//! the UNDER-approximating ("sound NO") checker.
//!
//! ```text
//! rustc -O -o campaign_dual campaign_dual.rs
//! ```
//!
//! No cargo, no crates.io, no network.
//!
//! # Which checker this is, and what its two answers mean
//!
//! The repository holds two checkers with opposite one-sidedness:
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
//! `campaign/campaign.rs` ran the first of those over the five-colour cyclic
//! phase rule with safe lights: 10 896 201 253 125 candidates, 47.4 h, and it
//! certified none.  That settles nothing, because its silence is empty.
//!
//! **This program is the dual of that campaign.**  It decides the same spaces
//! with `lasso_check`'s pipeline.  Its primary output is therefore not the
//! algorithms it refutes — there will be astronomically many and they are not
//! interesting one by one — but the list of algorithms it could **not** refute,
//! written to `--out`.  If that list is empty the null result of the earlier
//! campaign becomes an impossibility statement about the rule-restricted space;
//! if it is not, its members are the only places in that space where a
//! safe-light algorithm could be.
//!
//! # What a survivor is, and is not
//!
//! A survivor is an algorithm this program did not refute.  That is a statement
//! about this program, not about the algorithm.  It is **not** evidence that
//! the algorithm works: only `fast_check` can say that, and only by saying PASS.
//! Both silences are empty.
//!
//! An empty survivor list means "no algorithm of the cyclic phase rule at this
//! palette size and light model survives", which is a statement about the
//! rule-restricted space — never about all algorithms with that many colours.
//!
//! # Soundness: the rule that must not be broken
//!
//! A LIVELOCK must be a real livelock.  Everything the search explores is a
//! legal execution of the exact continuous model of Section 2 of
//! `paper/two-colour-impossibility.tex`: exact rational positions, the
//! five-event cycle, the readable colours of Definition 2.3, the readable
//! positions of Definition 2.4, rigid motion.  Restricting the ADVERSARY is
//! safe and only costs completeness — the affine quotient, the seven sampled
//! flight fractions, `--flight-keep` subsets, the state budgets, the coordinate
//! cap, `--no-colocated`.  EXTENDING the adversary is not safe, and neither is
//! any transition that no real execution performs: the `MISS` and
//! `SAME`/`NEAR`/`FAR` abstractions of `fast_check` are exactly that, and
//! importing them here would make every NO meaningless.  They are not here.
//!
//! Budget exhaustion reports UNDECIDED, never NO.  `campaign/RESULTS.md` §2.5
//! records a defect of exactly that shape in the earlier work — a coordinate cap
//! that silently dropped successors while the code still reported the space as
//! exhausted — so the four ways a candidate can end up undecided are counted and
//! reported separately here:
//!
//! ```text
//! exh    the reachable quotient graph was built in full, against the FULL
//!        adversary -- all seven flight samples, co-located Looks allowed --
//!        and every strongly connected component tested.  No larger budget can
//!        change this answer.
//! rexh   the same, but against a RESTRICTED adversary (--flight-keep or
//!        --no-colocated).  That graph is a subgraph of the full model's, so
//!        this is NOT budget-independence and nothing follows about the full
//!        model.  A restriction keeps a NO sound and makes `exh` unavailable;
//!        those are not the same thing, and confusing them was a real defect
//!        here (see Opts::full_adversary).
//! trunc  the state budget ran out.  The search saw a strict subgraph.
//! cap    a successor was dropped because its normalised coordinates exceeded
//!        COORD_CAP.  The search saw a strict subgraph, and no budget closes it.
//! ```
//!
//! Only `exh` means "the checker looked and found nothing".  The other three
//! mean "the checker was cut off".
//!
//! # Order of work, cheapest first
//!
//! 1. exact FSYNC — a fully synchronous execution is a legal asynchronous one
//!    and no Look in it overlaps a write, so an exact FSYNC livelock is a real
//!    livelock under any light consistency.  Deterministic, `n^2` states.
//! 2. exact SSYNC — same argument; `n^2` states, three successors each.
//! 3. exact ASYNC — bounded lasso search in the full model, at escalating state
//!    budgets, depth-first then breadth-first.
//! 4. one breadth-first pass with the flight sampling restricted by
//!    `--final-keep` (default: the fraction 0 alone).  A subset of the seven
//!    sampled fractions removes adversary moves, so a NO stays sound; the
//!    quotient graph collapses, so the same budget reaches much deeper.  This is
//!    the pass that emptied the three-colour residue (`scripts/classify.sh`).
//!    It is tried after the smallest full-mask budget and before the larger
//!    ones, because its graph is much the cheaper of the two.
//!
//! Stages 1 and 2 are light-independent and settle 98.7% of the four-colour
//! space and 99.98% of the five-colour one.  That is not the same as taking
//! most of the time, and measured here it does not: with safe lights they are
//! 2.2% of the four-colour cost and 31% of the five-colour one, because each of
//! the few candidates that get past them costs a large fraction of a
//! millisecond -- 0.38 ms at four colours, 0.80 ms at five.  The
//! obvious rewrite of `fsync_livelock` — the same predicate computed on the
//! functional graph of the round map in one pass — was written and measured
//! against this one on the same inputs and is 1.00x, so it is not here either.
//! See README.md, "Measured cost".
//!
//! # Provenance
//!
//! The model, the staged pipeline, the affine normalisation, the escalating
//! budgets and the certificate writer are transcribed from
//! `src/bin/lasso_check.rs`.  The cyclic phase rule decoder, the sharding, the
//! checkpointing and the chunked work pool are transcribed from
//! `campaign/campaign.rs`.  The decoder was checked against that program's own
//! by streaming both and comparing them byte for byte over every index at three
//! and four colours, at every level (`--dump-table`; the recipe is in
//! README.md), and `--selftest` re-checks it from the inside with an
//! independent re-encoder.
//!
//! Run `./campaign_dual --selftest` before launching anything.  See README.md.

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
fn witness_escalating(a: &Algo, o: &Opts, n: u32, out: &Outcome) -> Option<Cert> {
    const CEILING: usize = 4_000_000;
    let mask = if out.stage == Stage::AsyncKeep { o.final_mask } else { o.flight_mask };
    let mut b = out.budget.max(1000);
    loop {
        if let Some(c) = witness(a, o, n, b, mask) {
            return Some(c);
        }
        if b >= CEILING {
            return None;
        }
        b = (b * 8).min(CEILING);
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
    /// the eleven fields, in the order the checkpoint file stores them
    fn fields(&self) -> [u64; 11] {
        [
            self.scanned, self.considered, self.fsync, self.ssync, self.dfs, self.bfs,
            self.keep, self.exh, self.rexh, self.trunc, self.cap,
        ]
    }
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
}

struct Cert {
    init: [(i128, u32); 2],
    prefix: Vec<Ev>,
    loopv: Vec<Ev>,
    /// the exact observed position of each Look, in order (prefix then loop)
    obs: Vec<(i128, i128)>,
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
    let emit = |rq: &mut [RQ; 2], e: &Edge, obs: &mut Vec<(i128, i128)>| -> Ev {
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
        Ev { robot: e.robot, kind: ph, seen_col: e.seen_col }
    };
    for (_, e) in &stem {
        let ev = emit(&mut rq, e, &mut c.obs);
        c.prefix.push(ev);
    }
    for (_, e) in &cyc {
        let ev = emit(&mut rq, e, &mut c.obs);
        c.loopv.push(ev);
    }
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

fn selftest(full: bool, threads: usize) -> bool {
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

// ------------------------------------------------------------------- the CLI

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Sweep,
    Selftest(bool),
    Verify,
    List,
    Audit,
    Bench,
    DumpTable,
    DumpCodes,
}

struct Args {
    mode: Mode,
    colors: u32,
    level: Level,
    class_l: bool,
    threads: usize,
    shard: u64,
    shards: u64,
    out: String,
    out_explicit: bool,
    marks: String,
    state: String,
    progress_secs: u64,
    max_record: u64,
    chunk: Option<u64>,
    certificate: bool,
    opts: Opts,
    free: Vec<String>,
}

fn usage() -> ! {
    eprintln!(
        "usage: campaign_dual [options]

The UNDER-approximating campaign.  LIVELOCK is a proof of failure; silence
proves nothing.  The output that matters is --out, the algorithms it could NOT
refute.

modes (default: sweep the cyclic phase rule)
  --selftest [full]     known-answer tests, then exit.  Run this first.
  --verify CODE         decide one algorithm and print the detail
  --list                decide the code strings on stdin (one per line).
                        Single-threaded: --threads does not apply.
  --audit DIR           read DIR/state-I.txt for I in 0..N (N from --shard I/N)
                        and report campaign-level coverage from the checkpoints
                        alone.  Exits 1 unless every shard finished and the
                        per-shard scans sum to the whole space.
  --bench N             time the pipeline on N candidates drawn from the space
  --dump-table LO HI    write the raw (nc, mv) tables of indices [LO, HI) to
                        stdout, for comparison against another decoder
  --dump-codes LO HI    write the code strings of indices [LO, HI) to stdout,
                        so a slice of the space can be piped into any other
                        tool that reads code strings (lasso_check, fast_check)

the space
  --colors K            palette size (default 5)
  --level L             free | opp | sub | strict     (default free = clauses 1-3)
  --distance-aware      --verify / --list only: the codes carry s/d guards
                        (default: class L, which is what the rule produces)

the checker
  --light L             regular | safe | atomic       (default safe)
  --budgets L           escalating ASYNC state budgets, up to 4, comma separated
                        (default 20000,400000)
  --flight-keep L       which of the 7 sampled flight fractions a Look may use
                        (default 0,1,2,3,4,5,6 -- all of them)
  --final-keep L        mask of the final restricted pass  (default 0)
  --final-budget N      budget of that pass, 0 disables it  (default 50000)
  --skip-dfs            drop the depth-first ASYNC pass
  --skip-bfs            drop the breadth-first ASYNC pass
  --lean-bfs            2 bits per edge instead of a whole Edge (~4x the budget)
  --skip-sync           drop the exact FSYNC and SSYNC filters
  --skip-async          drop the ASYNC stage entirely
  --no-colocated        forbid co-located Looks (Lemma L3; only weakens the
                        adversary, so a NO stays sound)
  --no-early-exit       disable the O(1) back-edge test, leaving only Tarjan
  --certificate         --list / --verify: print a replayable JSON certificate
                        for every LIVELOCK, for scripts/check_certificate_n.py

the run
  --threads N           worker threads (default: all cores)
  --shard I/N           run only shard I of N (default 0/1)
  --out FILE            append survivors here, one code string per line
  --marks FILE          append '<marker> <states> <code>' for each survivor
  --state FILE          checkpoint file
  --progress SECS       progress line interval (default 300)
  --max-record N        stop writing survivors after N of them, keep counting
                        (default 10000000; 0 means no limit)
  --chunk N             work unit size (default: ~256 chunks per thread)

Resumable: it checkpoints to --state and, if that file exists, continues from
it.  The checkpoint records which space, shard and checker settings it belongs
to, and a mismatch is refused rather than resumed from.  It also records the
stage totals of the prefix it has finished, so a restart does not lose them and
does not double-count the chunks it re-scans.  Re-running a finished shard
re-prints its completion block from the checkpoint.

Markers: only `exh` means the checker looked and found nothing -- the whole
reachable graph was built against the FULL adversary.  `rexh` means the graph
was exhausted but the adversary had been restricted (--flight-keep or
--no-colocated), so nothing follows about the full model; `trunc` and `cap`
mean the search was cut off.  A restriction keeps a LIVELOCK sound and makes
`exh` unavailable; those are not the same thing."
    );
    std::process::exit(2)
}

fn parse_mask(s: &str) -> u8 {
    // bit 0 is always set: the fraction 0 is also the reading used when the
    // other robot is not in flight, so clearing it would not be a restriction
    // of the adversary but a different model
    let mut m = 1u8;
    for t in s.split(',') {
        let t = t.trim();
        if t.is_empty() {
            continue;
        }
        let i: usize = t.parse().unwrap_or_else(|_| usage());
        if i >= SAMPLES.len() {
            eprintln!("flight sample index {i} out of range 0..{}", SAMPLES.len() - 1);
            usage();
        }
        m |= 1 << i;
    }
    m
}

fn parse_args() -> Args {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let mut a = Args {
        mode: Mode::Sweep,
        colors: 5,
        level: Level::Free,
        class_l: true,
        threads: thread::available_parallelism().map(|p| p.get()).unwrap_or(1),
        shard: 0,
        shards: 1,
        out: String::new(),
        out_explicit: false,
        marks: String::new(),
        state: String::new(),
        progress_secs: 300,
        max_record: 10_000_000,
        chunk: None,
        certificate: false,
        opts: Opts {
            light: Light::Safe,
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
        },
        free: Vec::new(),
    };
    let mut i = 0;
    while i < argv.len() {
        let need = |i: usize| -> String { argv.get(i + 1).cloned().unwrap_or_else(|| usage()) };
        match argv[i].as_str() {
            "-h" | "--help" => usage(),
            "--selftest" => {
                let full = argv.get(i + 1).map(|s| s.as_str()) == Some("full");
                a.mode = Mode::Selftest(full);
                i += 1 + full as usize;
            }
            "--verify" => {
                a.mode = Mode::Verify;
                a.free.push(need(i));
                i += 2;
            }
            "--list" => {
                a.mode = Mode::List;
                i += 1;
            }
            "--audit" => {
                a.mode = Mode::Audit;
                a.free.push(need(i));
                i += 2;
            }
            "--bench" => {
                a.mode = Mode::Bench;
                a.free.push(need(i));
                i += 2;
            }
            "--dump-codes" => {
                a.mode = Mode::DumpCodes;
                a.free.push(need(i));
                a.free.push(argv.get(i + 2).cloned().unwrap_or_else(|| usage()));
                i += 3;
            }
            "--dump-table" => {
                a.mode = Mode::DumpTable;
                a.free.push(need(i));
                a.free.push(argv.get(i + 2).cloned().unwrap_or_else(|| usage()));
                i += 3;
            }
            "--colors" => {
                a.colors = need(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--level" => {
                a.level = match need(i).as_str() {
                    "free" => Level::Free,
                    "opp" => Level::Opp,
                    "sub" => Level::Sub,
                    "strict" => Level::Strict,
                    _ => usage(),
                };
                i += 2;
            }
            "--distance-aware" => {
                a.class_l = false;
                i += 1;
            }
            "--light" => {
                a.opts.light = match need(i).as_str() {
                    "regular" => Light::Regular,
                    "safe" => Light::Safe,
                    "atomic" => Light::Atomic,
                    _ => usage(),
                };
                i += 2;
            }
            "--budgets" => {
                let s = need(i);
                let mut b = [0usize; 4];
                let mut k = 0;
                for p in s.split(',') {
                    let p = p.trim();
                    if p.is_empty() {
                        continue;
                    }
                    if k == 4 {
                        eprintln!("at most four budgets");
                        usage();
                    }
                    b[k] = p.parse().unwrap_or_else(|_| usage());
                    k += 1;
                }
                if k == 0 {
                    usage();
                }
                a.opts.budgets = b;
                a.opts.nbudgets = k;
                i += 2;
            }
            "--flight-keep" => {
                a.opts.flight_mask = parse_mask(&need(i));
                i += 2;
            }
            "--final-keep" => {
                a.opts.final_mask = parse_mask(&need(i));
                i += 2;
            }
            "--final-budget" => {
                a.opts.final_budget = need(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--skip-dfs" => {
                a.opts.skip_dfs = true;
                i += 1;
            }
            "--skip-bfs" => {
                a.opts.skip_bfs = true;
                i += 1;
            }
            "--lean-bfs" => {
                a.opts.lean_bfs = true;
                i += 1;
            }
            "--skip-sync" => {
                a.opts.skip_sync = true;
                i += 1;
            }
            "--skip-async" => {
                a.opts.skip_async = true;
                i += 1;
            }
            "--no-colocated" => {
                a.opts.no_colocated = true;
                i += 1;
            }
            "--no-early-exit" => {
                a.opts.early_exit = false;
                i += 1;
            }
            "--certificate" => {
                a.certificate = true;
                i += 1;
            }
            "--threads" => {
                a.threads = need(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--shard" => {
                let s = need(i);
                let (l, r) = s.split_once('/').unwrap_or_else(|| usage());
                a.shard = l.parse().unwrap_or_else(|_| usage());
                a.shards = r.parse().unwrap_or_else(|_| usage());
                if a.shards == 0 || a.shard >= a.shards {
                    usage();
                }
                i += 2;
            }
            "--out" => {
                a.out = need(i);
                a.out_explicit = true;
                i += 2;
            }
            "--marks" => {
                a.marks = need(i);
                i += 2;
            }
            "--state" => {
                a.state = need(i);
                i += 2;
            }
            "--progress" => {
                a.progress_secs = need(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--max-record" => {
                a.max_record = need(i).parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--chunk" => {
                a.chunk = Some(need(i).parse().unwrap_or_else(|_| usage()));
                i += 2;
            }
            _ => usage(),
        }
    }
    if a.colors < 2 || a.colors as usize > MAXCOLORS {
        eprintln!("--colors must be between 2 and {MAXCOLORS}");
        usage();
    }
    // campaign/RESULTS.md §2.5(2): `--threads 0` in the earlier program printed
    // a full completion block and wrote an end-of-range checkpoint having
    // evaluated nothing.  Refuse it.
    if a.threads == 0 {
        eprintln!("--threads must be at least 1");
        usage();
    }
    if a.progress_secs == 0 {
        eprintln!("--progress must be at least 1");
        usage();
    }
    // `--chunk 0` reached a divide-by-zero deep inside the sweep and died with
    // a panic; refusing it here says what is wrong instead.
    if a.chunk == Some(0) {
        eprintln!("--chunk must be at least 1");
        usage();
    }
    if a.shards == 0 {
        eprintln!("--shard I/N needs N at least 1");
        usage();
    }
    if a.shard >= a.shards {
        eprintln!("--shard I/N needs I < N");
        usage();
    }
    // `--certificate` was accepted and silently ignored outside --list, so a
    // sweep asked for certificates produced none and exited 0.
    if a.certificate && a.mode != Mode::List && a.mode != Mode::Verify {
        eprintln!("--certificate works with --list and --verify only");
        usage();
    }
    let tag = format!("{}-{:?}-{:?}-{}of{}", a.colors, a.level, a.opts.light, a.shard, a.shards)
        .to_lowercase();
    if a.out.is_empty() {
        a.out = format!("survivors-{tag}.txt");
    }
    if a.state.is_empty() {
        a.state = format!("state-{tag}.txt");
    }
    a
}

// --------------------------------------------------------------- the campaign

// ------------------------------------------------------- the checkpoint file

/// First line of every checkpoint file.  The version is bumped whenever the
/// meaning of the rest changes, and a file that does not start with exactly
/// this is refused rather than guessed at.
const STATE_MAGIC: &str = "campaign_dual-state 3";

/// The identity of the work a checkpoint file describes, written into the file
/// and re-checked on every resume.
///
/// **Why this exists.**  Version 1 of this program stored a bare integer, and
/// the only guard on resume was `lo <= v <= hi`.  That is not a guard: a
/// four-colour shard 0/8 finishes at 17 006 112, and 17 006 112 sits perfectly
/// legitimately inside five-colour shard 0/8, so pointing a five-colour run at
/// the leftover file made it announce `resuming at 17006112` and skip
/// seventeen million candidates it had never looked at — with the internal
/// `scanned == hi - resume` assertion still passing, because `resume` is
/// exactly what was skipped.  That is the silent-skip failure
/// `campaign/RESULTS.md` §2.5 exists to stop, so the file now says what it is
/// and a mismatch is fatal.
///
/// Everything that changes *what is enumerated* is here, and so is everything
/// that changes *how a candidate is decided*.  The second group matters because
/// the stage counts and the survivor list carried across a resume would
/// otherwise be a mixture of two different checkers, and a mixture is not a
/// result anybody can state.  Changing a flag mid-campaign therefore means
/// starting the shard again, which is the honest cost of changing it.
/// Identity of the build that wrote a checkpoint.
///
/// `fingerprint` recorded the space, the shard and every checker flag, and
/// `read_state` refuses a checkpoint that does not match -- but it did not
/// record the *program*.  A different binary with the same flags, including
/// one with a broken state quotient, could therefore be pointed at a finished
/// directory and would print the previous build's totals as its own result,
/// with `--audit` still reporting COMPLETE.  Demonstrated, not imagined: a
/// build whose `normalise` clamps every coordinate at 6 reports the real
/// build's `19683 scanned / 129 survivors' without scanning a candidate.
/// That is exactly the shape of "apply a fix mid-campaign", which is what a
/// run measured in weeks invites.
///
/// It hashes the SOURCE, embedded at compile time, and not the executable:
/// `rustc -O` is not byte-reproducible here -- two builds of this very file
/// differ -- so hashing the binary would refuse to resume after any honest
/// rebuild, which on a multi-week campaign is worse than the hole it closes.
/// The source is the right notion anyway: it is the algorithm that must not
/// change under a checkpoint.  The cost is that the file has to be called
/// `campaign_dual.rs` when it is compiled, which is the documented build
/// command; a rename is a loud compile error, never a silent wrong answer.
///
/// FNV-1a: this separates builds, it is not asked to resist anyone.
fn build_id() -> &'static str {
    static ID: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    ID.get_or_init(|| {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for b in include_str!("campaign_dual.rs").bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        format!("{h:016x}")
    })
}

fn fingerprint(args: &Args, shard: u64, lo: u64, hi: u64, space: u64) -> String {
    let o = &args.opts;
    format!(
        "what colors={} level={:?} light={:?} space={space} shard={shard}/{} range={lo}..{hi}\n\
         how budgets={:?} final={}@{:07b} mask={:07b} \
         skip_sync={} skip_async={} skip_dfs={} skip_bfs={} lean_bfs={} \
         no_colocated={} early_exit={}\n\
         who build={}",
        args.colors, args.level, o.light, args.shards,
        &o.budgets[..o.nbudgets], o.final_budget, o.final_mask, o.flight_mask,
        o.skip_sync, o.skip_async, o.skip_dfs, o.skip_bfs, o.lean_bfs,
        o.no_colocated, o.early_exit,
        build_id(),
    )
}

fn state_text(fp: &str, done: u64, c: &Counts) -> String {
    let mut s = format!("{STATE_MAGIC}\n{fp}\ndone {done}\ncounts");
    for v in c.fields().iter() {
        s.push_str(&format!(" {v}"));
    }
    s.push('\n');
    s
}

/// Read a checkpoint.  `Ok(None)` means "no such file, start at `lo`"; any
/// file that exists and does not match is a hard error, never a silent restart
/// and never a silent skip.
///
/// The counts stored alongside the watermark are those of the *contiguous
/// prefix* `[lo, done)` and of nothing else, which is what makes them safe to
/// carry across a resume: the chunks that were in flight when the process died
/// are above `done`, are re-scanned, and are counted exactly once.
fn read_state(path: &str, fp: &str, lo: u64, hi: u64) -> Option<(u64, Counts)> {
    let txt = match fs::read_to_string(path) {
        Ok(t) => t,
        Err(_) => return None,
    };
    let die = |why: &str| -> ! {
        eprintln!(
            "refusing to resume from {path}: {why}.\n\
             A checkpoint that does not match the run would skip candidates \
             silently, which is the one\nfailure a campaign whose result is a \
             count cannot absorb.  Delete the file to restart this shard,\n\
             or point --state somewhere else."
        );
        std::process::exit(2);
    };
    let mut lines = txt.lines();
    match lines.next() {
        Some(l) if l == STATE_MAGIC => {}
        Some(l) if l.trim().parse::<u64>().is_ok() => die(
            "it is a bare watermark written by an older build, which records \
             neither what it was\ncounting nor the stage totals already earned",
        ),
        _ => die("it is not a campaign_dual checkpoint of this version"),
    }
    let mut got = String::new();
    for _ in 0..fp.lines().count() {
        match lines.next() {
            Some(l) => {
                if !got.is_empty() {
                    got.push('\n');
                }
                got.push_str(l);
            }
            None => die("it is truncated"),
        }
    }
    if got != *fp {
        eprintln!("checkpoint {path} describes a different run.");
        for (a, b) in got.lines().zip(fp.lines()) {
            if a != b {
                eprintln!("  file   : {a}");
                eprintln!("  wanted : {b}");
            }
        }
        die("configuration mismatch");
    }
    let done: u64 = match lines.next().and_then(|l| l.strip_prefix("done ")).and_then(|v| v.trim().parse().ok()) {
        Some(v) => v,
        None => die("the `done` line is missing or unreadable"),
    };
    let f: Vec<u64> = match lines.next().and_then(|l| l.strip_prefix("counts ")) {
        Some(rest) => {
            let v: Vec<u64> = rest.split_whitespace().filter_map(|t| t.parse().ok()).collect();
            if v.len() != 11 {
                die("the `counts` line does not have eleven fields");
            }
            v
        }
        None => die("the `counts` line is missing"),
    };
    // the fingerprint pins lo and hi, so this can only fail on a corrupt file
    if done < lo || done > hi {
        die("its watermark is outside the shard it claims to be");
    }
    let c = Counts::from_fields(&f);
    if c.scanned != done - lo {
        die("its stage counts do not cover exactly the prefix its watermark claims");
    }
    Some((done, c))
}

/// The work pool.  `next` is the lowest index never handed out; `active[t]` is
/// the start of the chunk worker `t` is inside, or `u64::MAX` between chunks.
///
/// **Why this is a Mutex and not two atomics.**  `campaign/RESULTS.md` §2.5(8)
/// records a checkpoint race in the earlier program: it advanced the shared
/// counter with `next.fetch_add` and only then published the claim with
/// `active[t].store`, both `Relaxed`.  A checkpoint sampled between those two
/// instructions sees the counter already past a chunk and the worker's slot
/// still empty, so the low-water mark it persists is *above* a chunk that has
/// not been started; a later resume then skips that chunk silently — up to
/// `threads x chunk` candidates never examined, with nothing in the output to
/// say so.
///
/// Here the claim and the registration happen inside one critical section, and
/// the checkpoint thread reads the counter and every slot inside the same lock,
/// so it always observes a consistent snapshot.  The invariant it relies on is
/// then immediate: for every chunk `[f, f + chunk)` that has been handed out and
/// not finished, either `next <= f` (not yet claimed) or `active[t] == f`, so
/// the minimum over `next` and the live slots is never above an unfinished
/// chunk.  The lock is taken twice per chunk — once to claim, once to release —
/// which at the default chunk size is once per few hundred thousand candidates.
///
/// **The committed prefix.**  The pool also carries the stage counts of the
/// contiguous run of chunks `[lo, commit_upto)` that have all finished.  A
/// chunk that finishes out of order goes into `pending` and is folded into
/// `committed` only once every chunk below it has finished too, so `committed`
/// always describes exactly the prefix the watermark names.  That is what lets
/// the counts be checkpointed: a process killed mid-shard re-scans the chunks
/// above the watermark, and because their counts were never committed they are
/// counted once, not twice.  Without it the only way to keep the stage totals
/// across a restart would be to append the logs and double-count the re-scan,
/// which on one measured shard was 31% of it.
///
/// `commit_upto` is also, by construction, the same number as the
/// `min(next, active...)` watermark: chunks are handed out in increasing order,
/// so the lowest unfinished chunk both blocks the commit and is the minimum of
/// those slots.  Both are computed and the identity is checked on every
/// checkpoint, because it is precisely the invariant a resume rests on.
struct Pool {
    next: u64,
    active: Vec<u64>,
    commit_upto: u64,
    committed: Counts,
    /// finished chunks `(from, to, counts)` waiting for an earlier one
    pending: Vec<(u64, u64, Counts)>,
}

impl Pool {
    /// Fold every finished chunk that is now contiguous with the prefix.
    fn drain_pending(&mut self) {
        loop {
            let mut k = None;
            for (j, e) in self.pending.iter().enumerate() {
                if e.0 == self.commit_upto {
                    k = Some(j);
                    break;
                }
            }
            match k {
                Some(j) => {
                    let e = self.pending.swap_remove(j);
                    self.committed.add(&e.2);
                    self.commit_upto = e.1;
                }
                None => return,
            }
        }
    }
}

/// Decrements the live-worker count on the way out, panic or not.  Without it
/// a worker that panicked would leave the count high, the checkpoint thread
/// would spin for ever and `thread::scope` — which joins that thread too —
/// would never return: an unattended run would hang instead of dying with the
/// panic message.
struct LiveGuard<'a>(&'a AtomicUsize);
impl Drop for LiveGuard<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

fn write_all(f: &Mutex<fs::File>, lines: &[String], what: &str) {
    if lines.is_empty() {
        return;
    }
    let mut g = f.lock().unwrap();
    let mut buf = String::new();
    for l in lines {
        buf.push_str(l);
        buf.push('\n');
    }
    // campaign/RESULTS.md §2.5(7): the earlier program discarded write errors,
    // so on a full disk survivors would be counted and not written.  A survivor
    // that cannot be written is a lost result, so stop.
    // `panic!` with a single literal does not interpolate under the 2015
    // edition, which is what a plain `rustc -O` selects, so the message is
    // built explicitly.
    g.write_all(buf.as_bytes())
        .unwrap_or_else(|e| panic!("{}", format!("writing {what}: {e}")));
    g.flush()
        .unwrap_or_else(|e| panic!("{}", format!("flushing {what}: {e}")));
}

fn run_campaign(args: &Args) {
    let src = Source::Pattern { n: args.colors, level: args.level };
    let space128 = src.space();
    if space128 > u64::MAX as u128 {
        // campaign/RESULTS.md §2.5(4): the earlier program wrapped here and
        // enumerated a truncated index range while still advertising the
        // palette size as supported.
        eprintln!(
            "the space at {} colours, level {:?}, is {space128}, which does not fit in a \
             u64 index.  Refusing to enumerate a truncated range.",
            args.colors, args.level
        );
        std::process::exit(2);
    }
    let space = space128 as u64;
    let lo = space / args.shards * args.shard + args.shard.min(space % args.shards);
    let hi = space / args.shards * (args.shard + 1) + (args.shard + 1).min(space % args.shards);

    let fp = fingerprint(args, args.shard, lo, hi, space);
    let (resume, base) = read_state(&args.state, &fp, lo, hi).unwrap_or((lo, Counts::default()));

    let o = &args.opts;
    eprintln!(
        "campaign_dual: {} | lights {:?}{}\n\
         under-approximating: LIVELOCK refutes, silence proves nothing\n\
         space {space} | shard {}/{} = [{lo}, {hi}) | resuming at {resume} | {} threads\n\
         ASYNC budgets {:?}{} | flight mask {:07b}{}",
        src.describe(),
        o.light,
        if o.no_colocated { " | no co-located Look" } else { "" },
        args.shard,
        args.shards,
        args.threads,
        &o.budgets[..o.nbudgets],
        if o.skip_dfs { " (bfs only)" } else if o.skip_bfs { " (dfs only)" } else { "" },
        o.flight_mask,
        if o.final_budget > 0 && o.final_mask != o.flight_mask {
            format!(" | final pass: mask {:07b} at budget {}", o.final_mask, o.final_budget)
        } else {
            " | no final restricted pass".to_string()
        },
    );
    if resume >= hi {
        // Still print the block, from the counts the checkpoint carries.  The
        // earlier build printed one line and exited, so a driver that
        // aggregates the logs saw a finished campaign as one that had scanned
        // nothing: re-running run.sh on a complete directory reported
        // `survivors: 0` with every stage total zero, which is indistinguishable
        // in form from a campaign that lost every shard.
        eprintln!("shard already complete; reporting it from the checkpoint");
        print_completion(args, &src, lo, hi, hi, &base, false, None);
        return;
    }

    let chunk = args
        .chunk
        .unwrap_or_else(|| ((hi - resume) / (args.threads as u64 * 256)).clamp(4096, 1 << 20));
    eprintln!(
        "chunk {chunk} ({} chunks, {:.0} per thread)\nsurvivors -> {}",
        (hi - resume).div_ceil(chunk),
        (hi - resume) as f64 / chunk as f64 / args.threads as f64,
        args.out
    );

    let pool = Mutex::new(Pool {
        next: resume,
        active: vec![u64::MAX; args.threads],
        commit_upto: resume,
        committed: Counts::default(),
        pending: Vec::new(),
    });
    let live = AtomicUsize::new(args.threads);
    let done = AtomicU64::new(0);
    // fsync ssync dfs bfs keep | exh rexh trunc cap
    let shared: [AtomicU64; 9] = Default::default();
    let recorded = AtomicU64::new(0);
    let capped_note = AtomicU64::new(0);
    let out = Mutex::new(
        fs::OpenOptions::new().create(true).append(true).open(&args.out).expect("cannot open --out"),
    );
    let marks = (!args.marks.is_empty()).then(|| {
        Mutex::new(
            fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&args.marks)
                .expect("cannot open --marks"),
        )
    });

    // bind references so the worker closures can be `move` (they need `t` by
    // value) without taking ownership of anything the checkpoint thread reads
    let marks = marks.as_ref();
    let (pool, live, done) = (&pool, &live, &done);
    let (shared, recorded, capped_note, out) = (&shared, &recorded, &capped_note, &out);
    let fp = &fp;

    let start = Instant::now();
    thread::scope(|sc| {
        // ---- checkpoint and progress
        sc.spawn(|| {
            let mut last = resume;
            let mut complained = false;
            let mut next_report = args.progress_secs;
            while live.load(Ordering::Relaxed) > 0 {
                thread::sleep(Duration::from_millis(500));
                let (watermark, sofar) = {
                    let p = pool.lock().unwrap();
                    // the old watermark: the lowest index any live worker might
                    // still be inside, or `next` if none is
                    let mut w = p.next.min(hi);
                    for &v in &p.active {
                        if v != u64::MAX && v < w {
                            w = v;
                        }
                    }
                    // The two must agree; see Pool.  If they ever do not, the
                    // committed prefix is not the prefix the watermark names
                    // and a resume from it would skip or double-count, so stop
                    // at once rather than persist it.
                    if p.commit_upto != w {
                        eprintln!(
                            "FATAL: checkpoint invariant broken: committed prefix ends at {} \
                             but the lowest unfinished chunk starts at {w}.  Refusing to write \
                             a checkpoint that would skip candidates.",
                            p.commit_upto
                        );
                        std::process::exit(3);
                    }
                    let mut c = base;
                    c.add(&p.committed);
                    (w, c)
                };
                if watermark > last {
                    // A checkpoint that cannot be written is not fatal -- the
                    // run continues and the work is not lost -- but it is not
                    // nothing either: the shard will restart further back than
                    // it needed to, and on a full disk the survivor writes are
                    // about to fail too, which IS fatal.  Say so once, rather
                    // than discarding the error (campaign/RESULTS.md §2.5(7)).
                    let tmp = format!("{}.tmp", args.state);
                    let wrote = fs::write(&tmp, state_text(fp, watermark, &sofar))
                        .and_then(|_| fs::rename(&tmp, &args.state));
                    match wrote {
                        Ok(()) => {
                            if complained {
                                eprintln!("checkpoint {} is writable again", args.state);
                                complained = false;
                            }
                            last = watermark;
                        }
                        Err(e) => {
                            if !complained {
                                eprintln!(
                                    "WARNING: cannot write the checkpoint {}: {e}.  The run \
                                     continues, but a restart will\nrepeat everything since {last}.",
                                    args.state
                                );
                                complained = true;
                            }
                        }
                    }
                }
                let el = start.elapsed().as_secs();
                if el >= next_report {
                    next_report = el - el % args.progress_secs + args.progress_secs;
                    let d = done.load(Ordering::Relaxed);
                    let rate = d as f64 / start.elapsed().as_secs_f64().max(1e-9);
                    let left = (hi - resume).saturating_sub(d) as f64 / rate.max(1.0);
                    let g = |i: usize| shared[i].load(Ordering::Relaxed);
                    eprintln!(
                        "  {:.4}% | {:.0}/s | eta {:.1} h | NO fsync={} ssync={} dfs={} bfs={} keep={} \
                         | SURVIVORS exh={} rexh={} trunc={} cap={}",
                        100.0 * d as f64 / (hi - resume) as f64,
                        rate,
                        left / 3600.0,
                        g(0), g(1), g(2), g(3), g(4), g(5), g(6), g(7), g(8),
                    );
                }
            }
        });

        // ---- workers
        for t in 0..args.threads {
            sc.spawn(move || {
                let _live = LiveGuard(live);
                let mut sr = mk_search(args.colors, o);
                let (perms, inv) = (Vec::new(), Vec::new());
                let mut digits: Vec<u32> = Vec::new();
                loop {
                    // claim and register in one critical section -- see Pool
                    let from = {
                        let mut p = pool.lock().unwrap();
                        let f = p.next;
                        if f >= hi {
                            break;
                        }
                        p.next = f + chunk;
                        p.active[t] = f;
                        f
                    };
                    let to = (from + chunk).min(hi);
                    let mut codes: Vec<String> = Vec::new();
                    let mut mk: Vec<String> = Vec::new();
                    let c = scan_range(
                        &src, o, &mut sr, from, to, &perms, &inv, &mut digits,
                        |a, out| {
                            let code = a.code();
                            if marks.is_some() {
                                mk.push(format!("{} {} {}", out.mark.tag(), out.states, code));
                            }
                            codes.push(code);
                        },
                    );
                    // Record before releasing the chunk, so that a checkpoint
                    // taken now cannot claim ground the survivors have not
                    // reached the file for.
                    if !codes.is_empty() {
                        let before = recorded.fetch_add(codes.len() as u64, Ordering::Relaxed);
                        let room = if args.max_record == 0 {
                            codes.len()
                        } else {
                            (args.max_record.saturating_sub(before) as usize).min(codes.len())
                        };
                        if room < codes.len() {
                            capped_note.fetch_add(1, Ordering::Relaxed);
                        }
                        write_all(&out, &codes[..room], &args.out);
                        if let Some(m) = marks {
                            write_all(m, &mk[..room], &args.marks);
                        }
                    }
                    for (i, v) in
                        [c.fsync, c.ssync, c.dfs, c.bfs, c.keep, c.exh, c.rexh, c.trunc, c.cap]
                        .iter()
                        .enumerate()
                    {
                        shared[i].fetch_add(*v, Ordering::Relaxed);
                    }
                    done.fetch_add(to - from, Ordering::Relaxed);
                    // Release the chunk and hand over its counts in ONE
                    // critical section, so the checkpoint thread can never see
                    // the slot free and the counts missing (which would persist
                    // a prefix whose totals understate it) nor the counts in
                    // and the slot still held.
                    let mut p = pool.lock().unwrap();
                    p.pending.push((from, to, c));
                    p.active[t] = u64::MAX;
                    p.drain_pending();
                }
                pool.lock().unwrap().active[t] = u64::MAX;
            });
        }
    });

    let (this_run, c) = {
        let p = pool.lock().unwrap();
        // campaign/RESULTS.md §2.5(2): the earlier program printed a computed
        // `hi - resume` rather than what it had measured, so a run that
        // evaluated nothing still printed a full completion block.  Measure,
        // then assert.
        assert!(p.pending.is_empty(), "a finished chunk was never committed");
        assert_eq!(p.commit_upto, hi, "the workers did not reach the end of the shard");
        assert_eq!(p.committed.scanned, hi - resume, "the workers did not scan the whole shard");
        let mut c = base;
        c.add(&p.committed);
        (p.committed, c)
    };
    this_run.check("campaign, this invocation");
    c.check("campaign, whole shard");
    assert_eq!(c.scanned, hi - lo, "the checkpointed prefix does not cover the shard");
    // The final checkpoint is what makes the shard count as done, campaign
    // wide: `--audit` reads it, and a shard whose checkpoint says less than
    // `hi` is reported as unfinished.  Losing it silently would turn a finished
    // shard into a coverage gap, so this one is fatal.
    let tmp = format!("{}.tmp", args.state);
    fs::write(&tmp, state_text(&fp, hi, &c))
        .and_then(|_| fs::rename(&tmp, &args.state))
        .unwrap_or_else(|e| panic!("{}", format!("writing the final checkpoint {}: {e}", args.state)));

    print_completion(
        args,
        &src,
        lo,
        hi,
        resume,
        &c,
        capped_note.load(Ordering::Relaxed) > 0,
        Some((start.elapsed(), this_run.scanned)),
    );
}

/// Campaign-level coverage, read from the checkpoint files and from nothing
/// else.
///
/// **Why not from the logs.**  A driver that aggregates the per-shard logs
/// cannot tell a complete campaign from a mutilated one.  A shard that dies
/// leaves a log with no completion block, and a bare `wait` in POSIX `sh`
/// returns 0 whatever its children did, so nothing notices; a re-run truncates
/// the logs of the shards that are already finished, and those shards then
/// print nothing at all.  Both were demonstrated: one campaign reported a
/// confident `survivors: 0` with stage totals summing to 17 222 of a
/// 19 683-candidate space, and a second, fully complete run of the same
/// directory reported every stage as zero.  For a campaign whose entire value
/// is that a survivor list is empty, an undercount is indistinguishable from a
/// coverage gap, and that is the one ambiguity it cannot absorb.
///
/// The checkpoint files are append-only in effect — each is rewritten in place
/// with a larger watermark and never truncated — so they survive restarts, and
/// each one states which shard of which space it belongs to.  Summing them is
/// therefore a coverage proof rather than a coverage impression.  Exits 1 if
/// the campaign is not provably complete.
fn mode_audit(args: &Args) {
    let src = Source::Pattern { n: args.colors, level: args.level };
    let space128 = src.space();
    if space128 > u64::MAX as u128 {
        eprintln!("the space at {} colours does not fit in a u64 index", args.colors);
        std::process::exit(2);
    }
    let space = space128 as u64;
    let dir = args.free[0].trim_end_matches('/').to_string();

    let mut total = Counts::default();
    let mut complete = 0u64;
    let mut missing: Vec<u64> = Vec::new();
    let mut partial: Vec<(u64, u64, u64)> = Vec::new();
    for i in 0..args.shards {
        let lo = space / args.shards * i + i.min(space % args.shards);
        let hi = space / args.shards * (i + 1) + (i + 1).min(space % args.shards);
        let path = format!("{dir}/state-{i}.txt");
        let fp = fingerprint(args, i, lo, hi, space);
        match read_state(&path, &fp, lo, hi) {
            None => missing.push(i),
            Some((done, c)) => {
                total.add(&c);
                if done >= hi {
                    complete += 1;
                } else {
                    partial.push((i, done, hi));
                }
            }
        }
    }

    let o = &args.opts;
    println!("=== campaign coverage ===");
    println!("space              : {}", src.describe());
    println!("lights             : {:?}", o.light);
    println!(
        "adversary          : flight mask {:07b}{}{}",
        o.flight_mask,
        if o.no_colocated { " | no co-located Look" } else { "" },
        if o.full_adversary() { "   (full)" } else { "   (RESTRICTED: exh is not available)" }
    );
    println!("shards             : {} complete of {}", complete, args.shards);
    println!(
        "candidates scanned : {} of {}  ({:.6}%)",
        total.scanned,
        space,
        100.0 * total.scanned as f64 / space as f64
    );
    println!("NO from exact FSYNC: {}", total.fsync);
    println!("NO from exact SSYNC: {}", total.ssync);
    println!("NO from ASYNC dfs  : {}", total.dfs);
    println!("NO from ASYNC bfs  : {}", total.bfs);
    println!("NO from final pass : {}", total.keep);
    println!("NO total           : {}", total.refuted());
    println!("SURVIVORS          : {}", total.survivors());
    println!("  exhausted  (exh) : {}", total.exh);
    println!("  restricted(rexh) : {}", total.rexh);
    println!("  truncated (trunc): {}", total.trunc);
    println!("  capped      (cap): {}", total.cap);

    let mut bad = false;
    if !missing.is_empty() {
        bad = true;
        println!("\nshards with no checkpoint at all ({}):", missing.len());
        let s: Vec<String> = missing.iter().take(20).map(|i| i.to_string()).collect();
        println!("  {}{}", s.join(" "), if missing.len() > 20 { " ..." } else { "" });
    }
    if !partial.is_empty() {
        bad = true;
        println!("\nshards still unfinished ({}):", partial.len());
        for &(i, done, hi) in partial.iter().take(20) {
            println!("  shard {i}: stopped at {done}, needs {hi}  ({} left)", hi - done);
        }
        if partial.len() > 20 {
            println!("  ...");
        }
    }
    if total.scanned != space {
        bad = true;
        println!(
            "\ncoverage shortfall: {} candidates of {space} were never examined",
            space - total.scanned
        );
    }
    // The survivor file must hold exactly the survivors the counts claim.  A
    // short file with full counts is what `--max-record` produces, and it is
    // also what a lost `survivors-i.txt` produces; either way the list is not
    // the result the counts describe.
    let sf = format!("{dir}/SURVIVORS.txt");
    if let Ok(t) = fs::read_to_string(&sf) {
        let n = t.lines().filter(|l| !l.trim().is_empty()).count() as u64;
        println!("\n{sf}: {n} line(s)");
        if n != total.survivors() {
            bad = true;
            println!(
                "  MISMATCH: the counts say {} survivors.  Either --max-record truncated the\n\
                 \x20 writing, or a per-shard survivor file is missing.  The file is not the result.",
                total.survivors()
            );
        }
    } else if total.survivors() > 0 {
        println!("\n{sf}: not present, but the counts claim {} survivors", total.survivors());
        bad = true;
    }

    println!();
    if bad {
        println!("*** INCOMPLETE: this campaign has NOT swept the space.  No count above is a");
        println!("*** statement about {}, and in particular an empty survivor list is not.", src.describe());
        std::process::exit(1);
    }
    println!("COMPLETE: every one of the {} shards finished, and the per-shard scans sum to", args.shards);
    println!("exactly {space}, the size of the space.  The stage totals above therefore");
    println!("account for every candidate.");
    println!();
    println!("What that licenses: {} of {} candidates carry an explicit infinite", total.refuted(), space);
    println!("execution and so cannot solve rendezvous.  The other {} are algorithms", total.survivors());
    println!("this program did not refute, which is not evidence that they work.  This is");
    println!("a statement about {}, not about {}-colour algorithms in general.", src.describe(), args.colors);
}

/// The completion block.  It reports the WHOLE shard `[lo, hi)`, not the part
/// this invocation happened to scan, because the number a campaign-level
/// aggregate needs is the shard's, and a restart must not be able to change it.
fn print_completion(
    args: &Args,
    src: &Source,
    lo: u64,
    hi: u64,
    resume: u64,
    c: &Counts,
    capped: bool,
    el: Option<(Duration, u64)>,
) {
    let o = &args.opts;
    println!("=== campaign_dual complete ===");
    println!("space              : {}", src.describe());
    println!("lights             : {:?}", o.light);
    println!(
        "adversary          : flight mask {:07b}{}{}",
        o.flight_mask,
        if o.no_colocated { " | no co-located Look" } else { "" },
        if o.full_adversary() { "   (full)" } else { "   (RESTRICTED: exh is not available)" }
    );
    println!("shard              : {}/{}  range [{lo}, {hi})", args.shard, args.shards);
    println!("candidates scanned : {} of {} (measured)", c.scanned, hi - lo);
    match el {
        Some((_, n)) if resume > lo => println!(
            "                     this invocation scanned {n}, resuming at {resume}; \
             {} were done and counted earlier",
            resume - lo
        ),
        None => println!("                     this invocation scanned 0: already complete"),
        _ => {}
    }
    println!("NO from exact FSYNC: {}", c.fsync);
    println!("NO from exact SSYNC: {}", c.ssync);
    println!("NO from ASYNC dfs  : {}", c.dfs);
    println!("NO from ASYNC bfs  : {}", c.bfs);
    println!("NO from final pass : {}", c.keep);
    println!("NO total           : {}", c.refuted());
    println!("SURVIVORS          : {}", c.survivors());
    println!("  exhausted  (exh) : {}   the graph was built in full against the full adversary; no budget changes this", c.exh);
    println!("  restricted(rexh) : {}   exhausted, but against a restricted adversary (--flight-keep / --no-colocated)", c.rexh);
    println!("  truncated (trunc): {}   the state budget ran out: the search was cut off", c.trunc);
    println!("  capped      (cap): {}   COORD_CAP dropped successors: the graph has holes", c.cap);
    println!("survivors written  : {}", args.out);
    if capped {
        println!(
            "*** --max-record {} reached: {} of the {} survivors were NOT written.\n\
             *** The counts above are exact; the file is not.  Re-run with a larger\n\
             *** --max-record, or shard more finely.",
            args.max_record,
            c.survivors().saturating_sub(args.max_record),
            c.survivors()
        );
    }
    if let Some((d, n)) = el {
        println!(
            "wall time          : {:.2} h   ({:.2} us/candidate/thread, this invocation)",
            d.as_secs_f64() / 3600.0,
            d.as_secs_f64() * 1e6 * args.threads as f64 / n.max(1) as f64
        );
    }
    println!();
    println!("A survivor is an algorithm this program did not refute.  That is a fact");
    println!("about this program, not about the algorithm: it is neither evidence that");
    println!("the algorithm solves rendezvous nor evidence that it does not.  Only");
    println!("fast_check saying PASS is the former.  An empty survivor list is a");
    println!("statement about the cyclic phase rule at this palette size, not about");
    println!("all {}-colour algorithms.", args.colors);
}

// ----------------------------------------------------------- the other modes

fn print_verdict(a: &Algo, out: &Outcome, o: &Opts) {
    println!("algorithm  : {}", a.code());
    // The adversary is echoed because the marker below is a claim about *this*
    // adversary and the reader cannot see the command line in a saved log.  A
    // run that restricts it cannot produce `exh` at all, which is the point.
    println!(
        "adversary  : lights {:?} | flight mask {:07b}{}{}",
        o.light,
        o.flight_mask,
        if o.no_colocated { " | no co-located Look" } else { "" },
        if o.full_adversary() { "   (full)" } else { "   (RESTRICTED: exh is not available)" }
    );
    println!("FSYNC exact: {}", if fsync_livelock(a) { "LIVELOCK" } else { "-" });
    println!("SSYNC exact: {}", if ssync_livelock(a) { "LIVELOCK" } else { "-" });
    match out.verdict {
        Verdict::Livelock => println!(
            "verdict    : LIVELOCK -- a sound NO, from stage {:?}.  There is an explicit\n\
             \x20            infinite execution; --list --certificate prints it.",
            out.stage
        ),
        Verdict::Unknown => println!(
            "verdict    : UNDECIDED, marker {} -- {}",
            out.mark.tag(),
            match out.mark {
                Mark::Exh =>
                    "the reachable quotient graph was built in full and every\n\
                     \x20            component tested.  No larger budget changes this.  It is still\n\
                     \x20            not a claim that the algorithm works.",
                Mark::RExh =>
                    "the graph was exhausted, but against a RESTRICTED\n\
                     \x20            adversary (--flight-keep and/or --no-colocated), so it is a\n\
                     \x20            subgraph of the full model's and nothing follows about the\n\
                     \x20            full model.",
                Mark::Trunc =>
                    "the state budget ran out.  The search saw a strict\n\
                     \x20            subgraph; nothing at all follows.",
                Mark::Cap =>
                    "COORD_CAP dropped successors, so the explored graph has\n\
                     \x20            holes no budget closes.  Nothing follows.",
            }
        ),
    }
    println!("states     : {}", out.states);
}

fn mode_verify(args: &Args) {
    let code = args.free[0].trim();
    let a = match Algo::parse(args.colors, args.class_l, code) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("cannot parse the code string: {e}");
            std::process::exit(2);
        }
    };
    let mut sr = mk_search(args.colors, &args.opts);
    let t = Instant::now();
    let out = decide(&mut sr, &a, &args.opts);
    print_verdict(&a, &out, &args.opts);
    println!("time       : {:.3?}", t.elapsed());
    if args.certificate && out.verdict == Verdict::Livelock {
        match witness_escalating(&a, &args.opts, args.colors, &out) {
            Some(c) => println!("[{}]", cert_json(&a, &c)),
            None => println!("(no explicit lasso extracted)"),
        }
    }
}

fn mode_list(args: &Args) {
    use std::io::BufRead;
    let mut sr = mk_search(args.colors, &args.opts);
    let stdin = std::io::stdin();
    let mut certs = Vec::new();
    let mut c = Counts::default();
    let mut survivors = Vec::new();
    // only when --out was given explicitly: parse_args fills in a default name
    // for the sweep, and --list should not litter the directory with it
    let out_file = args.out_explicit.then(|| {
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&args.out)
            .expect("cannot open --out")
    });
    for line in stdin.lock().lines() {
        let line = line.expect("stdin");
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        // tolerate the marker-prefixed form written by --marks, and the
        // "SOLUTION <code>" form printed by fast_check
        let code = t.split_whitespace().last().unwrap();
        let a = match Algo::parse(args.colors, args.class_l, code) {
            Ok(a) => a,
            Err(e) => {
                eprintln!("skipping unparsable line ({e}): {t}");
                continue;
            }
        };
        c.scanned += 1;
        let o = decide(&mut sr, &a, &args.opts);
        c.record(&o);
        if !args.certificate {
            println!(
                "{:<9} {:<10} states={:<9} {:<5} {}",
                match o.verdict {
                    Verdict::Livelock => "LIVELOCK",
                    Verdict::Unknown => "UNDECIDED",
                },
                format!("{:?}", o.stage),
                o.states,
                // the marker says how an UNDECIDED ended; a LIVELOCK does not
                // have one, and printing a filler value there would read as a
                // claim about a search that had already stopped
                match o.verdict {
                    Verdict::Livelock => "-",
                    Verdict::Unknown => o.mark.tag(),
                },
                code
            );
        } else {
            eprintln!(
                "{:<9} {:<10} {}",
                match o.verdict {
                    Verdict::Livelock => "LIVELOCK",
                    Verdict::Unknown => "UNDECIDED",
                },
                format!("{:?}", o.stage),
                code
            );
            if o.verdict == Verdict::Livelock {
                match witness_escalating(&a, &args.opts, args.colors, &o) {
                    Some(w) => certs.push(cert_json(&a, &w)),
                    None => certs.push(format!(
                        "{{\"error\": \"no lasso extracted\", \"code\": \"{code}\"}}"
                    )),
                }
            }
        }
        if o.verdict == Verdict::Unknown {
            survivors.push(a.code());
        }
    }
    if args.certificate {
        println!("[\n{}\n]", certs.join(",\n"));
    }
    if let Some(mut f) = out_file {
        survivors.sort();
        for s in &survivors {
            writeln!(f, "{s}").expect("writing --out");
        }
        eprintln!("survivors written to {}", args.out);
    }
    c.check("list");
    // All FOUR markers, so the breakdown sums to the total.  Omitting `rexh`
    // here was a real defect and it landed exactly on the README's own pass 3,
    // which runs --flight-keep 0 and therefore makes every survivor `rexh`:
    // the deciding pass of the documented recipe printed "SURVIVORS 7
    // (exh=0 trunc=0 cap=0)", whose reassuring all-zero breakdown reads as
    // "nothing was cut off" when the truth is the weakest marker there is.
    eprintln!(
        "read {} | NO fsync={} ssync={} dfs={} bfs={} keep={} \
         | SURVIVORS {} (exh={} rexh={} trunc={} cap={})",
        c.scanned, c.fsync, c.ssync, c.dfs, c.bfs, c.keep,
        c.survivors(), c.exh, c.rexh, c.trunc, c.cap
    );
    if !args.opts.full_adversary() {
        eprintln!(
            "  (the adversary was restricted, so no survivor here can be `exh`: \
             flight mask {:07b}{})",
            args.opts.flight_mask,
            if args.opts.no_colocated { ", no co-located Look" } else { "" }
        );
    }
}

/// Time the pipeline on a uniform sample of the space, separating the three
/// costs that matter: decoding, the two exact sync filters, and the general
/// ASYNC search.  Re-measure this on the machine that will run the campaign;
/// the cost is not uniform across the space, so scattered samples are the only
/// honest estimator.
fn mode_bench(args: &Args) {
    let src = Source::Pattern { n: args.colors, level: args.level };
    let space = src.space();
    if space > u64::MAX as u128 {
        eprintln!("space does not fit in a u64 index");
        std::process::exit(2);
    }
    let space = space as u64;
    let cnt: u64 = args.free[0].parse().unwrap_or_else(|_| usage());
    let mut rng = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng % space
    };
    let idx: Vec<u64> = (0..cnt).map(|_| next()).collect();

    // `black_box` on the decoded table, not on one cell of it: without it the
    // optimiser sees that only `nc[0]` is read, and `nc[0]` is the constant the
    // agreement clause forces, so it folds the whole decode away and the
    // "decode only" row measures nothing.  That mistake makes the sync filters
    // look more expensive than they are, which is exactly the number this
    // program exists to get right.
    let t = Instant::now();
    for &i in &idx {
        std::hint::black_box(Algo::pattern(args.colors, args.level, i));
    }
    let t_dec = t.elapsed();

    let t = Instant::now();
    let (mut nf, mut ns) = (0u64, 0u64);
    for &i in &idx {
        let a = std::hint::black_box(Algo::pattern(args.colors, args.level, i));
        if fsync_livelock(&a) {
            nf += 1;
        } else if ssync_livelock(&a) {
            ns += 1;
        }
    }
    let t_sync = t.elapsed();

    let mut sr = mk_search(args.colors, &args.opts);
    let t = Instant::now();
    let mut c = Counts::default();
    for &i in &idx {
        let a = std::hint::black_box(Algo::pattern(args.colors, args.level, i));
        let o = decide(&mut sr, &a, &args.opts);
        c.record(&o);
    }
    let t_all = t.elapsed();

    let per = |d: Duration| d.as_secs_f64() * 1e6 / cnt as f64;
    let secs = per(t_all) * space as f64 / 1e6;
    println!("sample             : {cnt} uniform draws from {space}");
    println!("decode only        : {:>8.3} us/candidate", per(t_dec));
    println!("decode+FSYNC+SSYNC : {:>8.3} us/candidate  (FSYNC {nf}, SSYNC {ns})", per(t_sync));
    println!("whole pipeline     : {:>8.3} us/candidate", per(t_all));
    println!(
        "   of which: decode {:>6.1}%   sync filters {:>6.1}%   ASYNC search {:>6.1}%",
        100.0 * t_dec.as_secs_f64() / t_all.as_secs_f64(),
        100.0 * (t_sync.as_secs_f64() - t_dec.as_secs_f64()) / t_all.as_secs_f64(),
        100.0 * (t_all.as_secs_f64() - t_sync.as_secs_f64()) / t_all.as_secs_f64(),
    );
    println!(
        "verdicts           : NO fsync={} ssync={} dfs={} bfs={} keep={} | SURVIVORS {} \
         (exh={} rexh={} trunc={} cap={})",
        c.fsync, c.ssync, c.dfs, c.bfs, c.keep, c.survivors(), c.exh, c.rexh, c.trunc, c.cap
    );
    println!(
        "whole space at this rate: {:.3e} core-seconds = {:.2} core-hours = {:.1} core-days",
        secs,
        secs / 3600.0,
        secs / 86400.0
    );
    println!(
        "\n(Two warnings.  The cost is not uniform across the space -- regions dense\n\
         in survivors spend thousands of times longer in the ASYNC search -- so this\n\
         is an estimate from a uniform sample, not a measurement of a run; and with a\n\
         small sample it is dominated by the handful of draws that reach that search,\n\
         so the figure is not stable below about a million draws.  Run it on an idle\n\
         machine: on a loaded one it measures the load.)"
    );
}

/// Write the raw decoded tables of `[lo, hi)` to stdout: for each index,
/// `n*n` bytes of next-colour followed by `n*n` bytes of move.  Two decoders
/// agree exactly when their streams are byte-identical, which is how the
/// decoder here was checked against `campaign/campaign.rs` (README.md).
fn mode_dump(args: &Args) {
    let lo: u64 = args.free[0].parse().unwrap_or_else(|_| usage());
    let hi: u64 = args.free[1].parse().unwrap_or_else(|_| usage());
    let n = args.colors;
    let cells = (n * n) as usize;
    let stdout = std::io::stdout();
    let mut w = std::io::BufWriter::with_capacity(1 << 20, stdout.lock());
    let mut buf = vec![0u8; 2 * cells];
    for i in lo..hi {
        let a = Algo::pattern(n, args.level, i);
        buf[..cells].copy_from_slice(&a.nc[..cells]);
        buf[cells..].copy_from_slice(&a.mv[..cells]);
        w.write_all(&buf).expect("stdout");
    }
    w.flush().expect("stdout");
}

/// Write the code strings of `[lo, hi)` to stdout, one per line.
fn mode_dump_codes(args: &Args) {
    let lo: u64 = args.free[0].parse().unwrap_or_else(|_| usage());
    let hi: u64 = args.free[1].parse().unwrap_or_else(|_| usage());
    let stdout = std::io::stdout();
    let mut w = std::io::BufWriter::with_capacity(1 << 20, stdout.lock());
    for i in lo..hi {
        writeln!(w, "{}", Algo::pattern(args.colors, args.level, i).code()).expect("stdout");
    }
    w.flush().expect("stdout");
}

fn main() {
    let args = parse_args();
    match args.mode {
        Mode::Selftest(full) => {
            println!("campaign_dual self-test ({}):", if full { "full" } else { "quick" });
            let ok = selftest(full, args.threads);
            println!("{}", if ok { "\nall checks passed" } else { "\nSELF-TEST FAILED" });
            std::process::exit(if ok { 0 } else { 1 });
        }
        Mode::Verify => mode_verify(&args),
        Mode::List => mode_list(&args),
        Mode::Audit => mode_audit(&args),
        Mode::Bench => mode_bench(&args),
        Mode::DumpTable => mode_dump(&args),
        Mode::DumpCodes => mode_dump_codes(&args),
        Mode::Sweep => run_campaign(&args),
    }
}
