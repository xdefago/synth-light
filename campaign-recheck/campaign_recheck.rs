//! `campaign_recheck` — re-run, with the CORRECTED abstraction, every published
//! count that the `fast_check` unsoundness can have touched.
//!
//! Standalone and dependency-free:
//!
//! ```text
//! rustc -O -o campaign_recheck campaign_recheck.rs
//! ```
//!
//! No cargo, no crates.io, no network, no files from the repository are needed
//! at run time.  `./run.sh` builds it, gates on `selftest`, and drives the jobs.
//!
//! # The defect, in one page
//!
//! `src/bin/fast_check.rs` is the project's OVER-approximating checker.  It is
//! meant to grant the adversary every behaviour the exact model has and some it
//! has not, so that `PASS` is a proof and `fail` means nothing.  It did not.
//! Six three-colour distance-aware algorithms are certified `PASS` by it and
//! refuted by the under-approximating `src/bin/lasso_check.rs`, whose
//! refutations were validated independently by `scripts/check_certificate_n.py`.
//! Two restrictions of the adversary, which interact:
//!
//! 1. **Which rule fires.**  `fast_check` fires the co-located rule exactly when
//!    the position *class* is `SAME`.  The model fires it when the Look
//!    *observes* the other robot at the looker's own position — and an
//!    observation is not a position, because a Look may catch a robot anywhere
//!    along its flight.  While the robots are apart the other may be seen at the
//!    looker's position; while they are together it may be seen away from it.
//!    Offering one rule is an under-approximation at that step.  The same
//!    clause also collapses the destination to `MISS` whenever the other robot
//!    is in flight, which is a second restriction hiding inside the first.
//!
//! 2. **Where a completing move lands.**  `end_move` sends `ToOther` to `SAME`
//!    and otherwise keeps the class, so from `SAME` the robots can never
//!    separate and a move computed while apart is forced to land on the other
//!    robot.  In the exact model that depends on when the destination was
//!    computed and on what has happened since.
//!
//! This program carries BOTH relations:
//!
//! * [`Rel::Shipped`] is `src/bin/fast_check.rs` transcribed verbatim — three
//!   position classes, no normalisation, `sp = (pos == SAME)`, in-flight
//!   destinations collapsed to `MISS`, the deterministic `end_move`.  It is here
//!   so that every published number can be re-derived *inside this binary*
//!   rather than compared against a figure in a README, and so that the
//!   differential has a relation known to be wrong to be tested against.
//! * [`Rel::Corrected`] is `src/bin/fast_check2.rs`: two classes, a normalising
//!   `enc`, both rules offered when the other robot is in flight with the full
//!   destination fan-out, and `em_spec` in place of `end_move`.  It models
//!   **rigid** motion and `FAR` is deleted (Option R).
//!
//! Every job runs both over the same space in one pass and reports the two
//! verdict sets and their difference, so a job is self-certifying: it reproduces
//! the published count as the shipped relation's answer at the same time as it
//! computes the corrected one.
//!
//! # What this changes, directionally
//!
//! Three independent changes, with three different signs:
//!
//! | | effect on the adversary | can flip |
//! |---|---|---|
//! | Δ1 which rule fires, and the Look fan-out | adds behaviour | `PASS` → `fail` |
//! | Δ2 `em_spec` at `END_MOVE` | adds behaviour | `PASS` → `fail` |
//! | Δ3 Option R: rigid motion, `FAR` deleted | removes behaviour | `fail` → `PASS` |
//!
//! So **no certification result is immune**: every `PASS` set can both shrink
//! and grow.  What *is* immune is every refutation, because a refutation
//! exhibits an execution, and `lasso_check`, `campaign_dual` and
//! `campaign_cover` all already model rigid motion
//! (`campaign_dual.rs:976` — "rigid motion: the commanded move completes").
//! Δ3 cannot touch an execution that never used non-rigidity.  See the README
//! for which published numbers that settles without any compute.
//!
//! The class-L immunity argument is weaker than it looks and this binary tests
//! it rather than assuming it.  It is sound for the *rule selection* alone:
//! `Algo::idx` ignores `same_position` when `class_l`, so the two branches of
//! the in-flight clause look up the same table entry.  But they do not take the
//! same step — the corrected branch offers pendings `{STAY, OTHER, HALF, MISS}`
//! where the shipped one offers `{MISS}`, and that fan-out is a property of the
//! transition relation, not of the rule table.  `selftest` runs the differential
//! against the shipped relation restricted to class-L algorithms, so whether
//! class-L results are exposed is measured here and printed, not argued.

use std::collections::{HashSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::io::{BufRead, Write as _};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

// ------------------------------------------------------------------- algebra

const SAME: u32 = 0;
/// "apart".  Named `NEAR` for continuity with `Robots.pml` and `fast_check`.
const NEAR: u32 = 1;
/// Third position class of the SHIPPED relation only.  The corrected relation
/// has no `FAR`: see Option R in the README.
const FAR: u32 = 2;

const P_LOOK: u32 = 0;
const P_BCOMP: u32 = 1;
const P_ECOMP: u32 = 2;
const P_BMOVE: u32 = 3;
const P_EMOVE: u32 = 4;

const M_STAY: u32 = 0;
const M_HALF: u32 = 1;
const M_OTHER: u32 = 2;
const M_MISS: u32 = 3;

/// Largest palette supported.
const MAXCOLORS: usize = 8;

/// Successor-buffer bound, *derived* rather than guessed — a fixed buffer
/// silently overrun by new branching is a defect class this project has shipped
/// once before, and `fast_check_fix.rs` had to double this constant for exactly
/// that reason.  Per activated robot, in the corrected relation:
///
/// * a Look with the other robot **not** in flight offers one successor per
///   readable colour: at most `n ≤ MAXCOLORS`;
/// * a Look with the other robot in flight offers at most `4` — the colour is
///   then unique, because `phase_o == eCompute` (which widens the readable set)
///   and `phase_o == eMove` (which is what in flight means) are disjoint phases,
///   and the clause offers one co-located successor plus at most three apart
///   ones;
/// * an `END_MOVE` offers at most `3`, the widest cell of [`em_spec`];
/// * every other event offers exactly `1`.
///
/// A robot therefore contributes at most `max(n, 4)` and a configuration at most
/// twice that.  The shipped relation never exceeds `2 * n`.  `succs` asserts the
/// bound in debug builds and `selftest` checks it against real reachable graphs
/// in release.
const MAXSUCC: usize = 2 * if MAXCOLORS > 4 { MAXCOLORS } else { 4 };

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Light {
    Atomic,
    Regular,
    Safe,
}

impl Light {
    fn parse(s: &str) -> Option<Light> {
        match s {
            "atomic" => Some(Light::Atomic),
            "regular" => Some(Light::Regular),
            "safe" => Some(Light::Safe),
            _ => None,
        }
    }
    fn name(self) -> &'static str {
        match self {
            Light::Atomic => "atomic",
            Light::Regular => "regular",
            Light::Safe => "safe",
        }
    }
}

/// Which clauses of the cyclic phase rule are assumed.  Transcribed from
/// `campaign/campaign.rs` and `src/bin/fast_check.rs` so that the index spaces
/// agree candidate for candidate.
///
/// `Sub` and `Strict` are never run as jobs — by the freezing argument of
/// `fast_check`'s header they are empty from four colours on — but they are kept
/// so that the vocabulary and the index spaces match `campaign/campaign.rs`
/// level for level, and `selftest` enumerates `Strict` as a decoder check.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[allow(dead_code)]
enum Level {
    /// clauses 1–3: every other rule keeps its colour but may move freely
    Free,
    /// only predecessor rules may move; the rest is Stay
    Sub,
    /// clauses 1–4: predecessor rules may move, and each opposite pair has
    /// exactly one `ToOther` and one `Stay`
    Opp,
    /// nothing outside agreement and successor rules acts at all
    Strict,
}

impl Level {
    /// Kept beside `name` so the two are read together; the jobs name a level
    /// rather than parsing one from the command line.
    #[allow(dead_code)]
    fn parse(s: &str) -> Option<Level> {
        match s {
            "free" => Some(Level::Free),
            "sub" => Some(Level::Sub),
            "opp" => Some(Level::Opp),
            "strict" => Some(Level::Strict),
            _ => None,
        }
    }
    fn name(self) -> &'static str {
        match self {
            Level::Free => "free",
            Level::Sub => "sub",
            Level::Opp => "opp",
            Level::Strict => "strict",
        }
    }
}

/// Which transition relation to check with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rel {
    /// `src/bin/fast_check.rs`, verbatim.  Unsound: see the module docs.
    Shipped,
    /// `src/bin/fast_check2.rs`, the repair.
    Corrected,
}

impl Rel {
    fn parse(s: &str) -> Option<Rel> {
        match s {
            "shipped" | "fast_check" => Some(Rel::Shipped),
            "corrected" | "fast_check2" => Some(Rel::Corrected),
            _ => None,
        }
    }
    fn name(self) -> &'static str {
        match self {
            Rel::Shipped => "shipped",
            Rel::Corrected => "corrected",
        }
    }
    fn npos(self) -> u32 {
        match self {
            Rel::Shipped => 3,
            Rel::Corrected => 2,
        }
    }
}

// ----------------------------------------------------------------- algorithms

/// A full-lights algorithm as a flat table, indexed exactly as in
/// `fast_check::Algo`, `fast_check2::Algo`, `lasso_check::Algo` and
/// `campaign_cover::Algo`, so code strings are interchangeable between all of
/// them.
///
/// Only `ModelKind::Full` is implemented, because every published result this
/// program re-runs is a `full` or `-L full` result.  `external`/`internal` would
/// need their own index map and are refused rather than silently mis-decoded.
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

    /// Guard index.  Distance-aware models list the `Same` guards first, as the
    /// project's generator does.  **`same_position` is ignored for class L** —
    /// this one line is the whole of the class-L immunity argument for defect
    /// (1), and the whole of its limit: it says the two branches look up the
    /// same entry, not that they take the same step.
    #[inline(always)]
    fn idx(&self, same_position: bool, me: u32, other: u32) -> usize {
        let base = (self.n * self.n) as usize;
        let off = (me * self.n + other) as usize;
        if self.class_l {
            off
        } else if same_position {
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

    /// Build from one digit per guard, a digit being `move * n + new_colour`.
    fn from_digits(n: u32, class_l: bool, digits: &[u32]) -> Self {
        let mut a = Algo::new(n, class_l);
        for (i, d) in digits.iter().enumerate() {
            a.nc[i] = (d % n) as u8;
            a.mv[i] = (d / n) as u8;
        }
        a
    }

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
            if !class_l && gb[2] != b's' && gb[2] != b'd' {
                return Err(format!("malformed guard \"{g}\""));
            }
            let sp = class_l || gb[2] == b's';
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

    /// unordered pairs of colours neither equal nor adjacent in the cycle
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

    fn pattern_free_moves(n: u32, level: Level) -> u32 {
        match level {
            Level::Free => n * n - 2 * n,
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

    fn pattern_count(n: u32, level: Level) -> u64 {
        (3 * n as u64).pow(n)
            * 3u64.pow(Self::pattern_free_moves(n, level))
            * 2u64.pow(if level == Level::Opp {
                Self::opposite_pairs(n).len() as u32
            } else {
                0
            })
    }

    /// The `idx`-th class-L algorithm following the cyclic phase rule.
    /// Transcribed from `fast_check::Algo::pattern`; `selftest --full` checks
    /// the decoder is injective and that its image has the size
    /// `pattern_count` claims.
    fn pattern(n: u32, level: Level, idx: u64) -> Algo {
        let mut a = Algo::new(n, true);
        let mut v = idx;
        for c in 0..n {
            let i = a.idx(false, c, c);
            a.nc[i] = ((c + 1) % n) as u8;
            a.mv[i] = if c == 0 { M_HALF as u8 } else { M_STAY as u8 };
            let d = (v % (3 * n as u64)) as u32;
            v /= 3 * n as u64;
            let j = a.idx(false, c, (c + 1) % n);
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
                let k = a.idx(false, c, o);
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
                a.mv[a.idx(false, from, to)] = M_OTHER as u8;
                a.mv[a.idx(false, to, from)] = M_STAY as u8;
            }
        }
        a
    }

    /// Lexicographically smallest of its colour-permutation class?  Identical to
    /// `fast_check`'s test, so the two enumerate the same representatives.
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

    /// Do the co-located rules differ from the apart rules anywhere?  This is
    /// the *precondition* of defect (1): an algorithm whose two halves agree
    /// everywhere is a class-L algorithm in distance-aware clothing and the rule
    /// selection cannot matter for it.  Reported by the jobs so that a verdict
    /// that did not move is distinguishable from one that could not have moved.
    fn distance_aware_in_effect(&self) -> bool {
        if self.class_l {
            return false;
        }
        for me in 0..self.n {
            for ot in 0..self.n {
                if self.get(true, me, ot) != self.get(false, me, ot) {
                    return true;
                }
            }
        }
        false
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

// --------------------------------------------------------------- END_MOVE

/// Effect of `END_MOVE` in `Robots.pml` and in `fast_check`: deterministic.
///
/// Used by the SHIPPED relation everywhere, and by the FSYNC/SSYNC pre-filters
/// of **both** relations.  At a synchronous round boundary both pendings are
/// STAY and no robot is ever in flight, so `sp = (pos == SAME)` is exact there
/// and every nondeterministic cell of [`em_spec`] — all of which involve MISS —
/// is unreachable.  Neither defect can be exercised by a synchronous round,
/// which is why the pre-filters are left exactly as they were.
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

/// Effect of `END_MOVE` in the **exact** model, abstracted: the new position
/// class, and every pending the *other* robot may then have.  `p != M_STAY`, and
/// `pos`/`op` come from a normalised state (so `pos == SAME` implies
/// `p == M_MISS` and `op ∈ {M_STAY, M_MISS}`).
///
/// Writing `τ` for the effective target, the lander sets `pos_i ← τ_i` and
/// leaves `τ_i` alone.  The new class is `SAME` **iff** `pend_i = OTHER`, which
/// is exact — including from `MISS`, since `τ_i ∉ {pos_i, pos_o, mid}` forces
/// `τ_i ≠ pos_o`.  For the other robot the three named points become
/// `(pos_o, τ_i, ½(pos_o + τ_i))` and its pending is re-read against them.
/// Four cells are genuinely undecidable in this vocabulary and there the
/// abstraction branches — that is defect (2).  `end_move` above implements the
/// single cell `HALF/HALF → OTHER` and sends every other case to `MISS`.
///
/// `selftest` checks exhaustively that `end_move`'s single outcome lies inside
/// this set on every normalised cell, which is the simulation obligation at
/// `END_MOVE` reduced to a finite table.
#[inline(always)]
fn em_spec(pos: u32, p: u32, op: u32) -> (u32, [u32; 3], usize) {
    let npos = if pos != SAME && p == M_OTHER { SAME } else { NEAR };
    if op == M_STAY {
        return (npos, [M_STAY, 0, 0], 1);
    }
    let (b, k): ([u32; 3], usize) = match (pos, p, op) {
        // Leaving a common point: `τ_o` may be anywhere except `pos_o`.
        (SAME, _, _) => ([M_OTHER, M_HALF, M_MISS], 3),
        // Landing ON the other robot: its three named points collapse.
        (_, M_OTHER, _) => ([M_MISS, 0, 0], 1),
        // Landing on the midpoint.
        (_, M_HALF, M_HALF) => ([M_OTHER, 0, 0], 1),
        (_, M_HALF, M_OTHER) => ([M_MISS, 0, 0], 1),
        (_, M_HALF, _) => ([M_HALF, M_MISS, 0], 2),
        // Landing somewhere unnameable.
        (_, _, M_HALF) => ([M_MISS, 0, 0], 1),
        (_, _, M_OTHER) => ([M_HALF, M_MISS, 0], 2),
        _ => ([M_OTHER, M_HALF, M_MISS], 3),
    };
    (npos, b, k)
}

// ------------------------------------------------------------- FSYNC / SSYNC
//
// Under FSYNC and SSYNC a whole round is atomic, so the only observable
// configurations are `(position, colour_a, colour_b)` at round boundaries, where
// both pending moves are STAY.  `position == SAME` there means GATHERED, which
// the schedulers treat as terminal.  Both relations share these filters.

#[inline]
fn fsync_round(a: &Algo, pos: u32, ca: u32, cb: u32) -> (u32, u32, u32) {
    let sp = pos == SAME;
    let (nca, mva) = a.get(sp, ca, cb);
    let (ncb, mvb) = a.get(sp, cb, ca);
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

#[inline]
fn ssync_single(a: &Algo, pos: u32, cm: u32, co: u32) -> (u32, u32) {
    let sp = pos == SAME;
    let (nc, mv) = a.get(sp, cm, co);
    let p = if sp { M_STAY } else { mv };
    let pos = if p != M_STAY { end_move(pos, p, M_STAY).0 } else { pos };
    (pos, nc)
}

fn check_fsync(a: &Algo) -> bool {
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

fn check_ssync(a: &Algo) -> bool {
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
                    continue;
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
    !has_bad_scc(ns, &inits, |s| succ[s][..nsucc[s]].to_vec())
}

/// Tarjan search for an SCC holding an A-activation, a B-activation and a state
/// that is not gathered.  Used by the SSYNC filter only; the ASYNC checker has
/// its own allocation-free version inside [`Checker::check`].
fn has_bad_scc<F>(nstates: usize, inits: &[usize], succ: F) -> bool
where
    F: Fn(usize) -> Vec<(usize, u8)>,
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
                    let (mut a, mut b) = (false, false);
                    for &m in &members {
                        for (w, lab) in succ(m) {
                            if comp[w] == id {
                                a |= lab & 1 != 0;
                                b |= lab & 2 != 0;
                            }
                        }
                    }
                    if a && b {
                        return true;
                    }
                }
            }
        }
    }
    false
}

// --------------------------------------------------------------- ASYNC model

/// Per-robot state, packed as `((phase * n + colour) * n + next_colour) * 4 + pending`.
#[inline(always)]
fn mk(n: u32, phase: u32, color: u32, ncol: u32, pend: u32) -> u32 {
    ((phase * n + color) * n + ncol) * 4 + pend
}

/// Re-usable working memory for checking many algorithms of the same model with
/// one relation.
struct Checker {
    n: u32,
    light: Light,
    rel: Rel,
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
    fn new(n: u32, light: Light, rel: Rel) -> Self {
        let rmul = (5 * n * n * 4) as usize;
        let nstates = rel.npos() as usize * rmul * rmul;
        Checker {
            n,
            light,
            rel,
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

    /// Bytes of working memory per checker, for the README's memory table.
    fn footprint(n: u32, rel: Rel) -> usize {
        let rmul = (5 * n * n * 4) as usize;
        let ns = rel.npos() as usize * rmul * rmul;
        // gen + index + low (4 each) + onstk (1) + comp (8)
        ns * (4 + 4 + 4 + 1 + 8)
    }

    /// Encode.  The corrected relation **normalises**: at `SAME` the three
    /// points `pos_i`, `pos_o` and the midpoint are one and the same, so `STAY`,
    /// `ToOther` and `ToHalf` all say "my target is the common point" and must
    /// be one abstract value.  Collapsing them is what makes
    /// `GATHERED ⟺ SAME ∧ both STAY` exact and `in_flight ⟺ eMove ∧ pend ≠ STAY`
    /// exact, and it is why the corrected graph is *smaller* than the shipped
    /// one despite the extra nondeterminism.  The shipped relation does not
    /// normalise, which is transcribed here unchanged.
    #[inline(always)]
    fn enc(&self, pos: u32, ra: u32, rb: u32) -> u32 {
        let (ra, rb) = if self.rel == Rel::Corrected && pos == SAME {
            let norm = |r: u32| if r % 4 == M_MISS { r } else { r - (r % 4) };
            (norm(ra), norm(rb))
        } else {
            (ra, rb)
        };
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

    /// Colours a Look may return, per `CONSISTENCY` in `Robots.pml`.  Identical
    /// in both relations and read at exactly this one site, which is what makes
    /// the containment `Certified(safe) ⊆ Certified(regular) ⊆ Certified(atomic)`
    /// hold for the corrected relation as it did for the shipped one: the safe
    /// graph contains the regular one edge for edge on the same states from the
    /// same initial configurations.  `selftest` checks the containment on a
    /// sample rather than leaving it as an argument.
    #[inline(always)]
    fn readable(&self, ot: u32, seen: &mut [u32; MAXCOLORS]) -> usize {
        let other_computing = self.phase(ot) == P_ECOMP;
        let (oc, on) = (self.color(ot), self.ncol(ot));
        match self.light {
            _ if !other_computing => {
                seen[0] = oc;
                1
            }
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
    }

    /// Successors of `s`.  Label 1 = robot A was activated, 2 = robot B.
    #[inline(always)]
    fn succs(&self, a: &Algo, s: u32, out_s: &mut [u32; MAXSUCC], out_l: &mut [u8; MAXSUCC]) -> usize {
        match self.rel {
            Rel::Shipped => self.succs_shipped(a, s, out_s, out_l),
            Rel::Corrected => self.succs_corrected(a, s, out_s, out_l),
        }
    }

    /// `src/bin/fast_check.rs::Checker::succs`, transcribed verbatim.
    ///
    /// Kept because a job that re-derives a published number inside the same
    /// binary that computes the new one is self-certifying, and because the
    /// differential needs a relation that is known to be wrong in order to show
    /// that it is looking at all.  Nothing except the `shipped` jobs and the
    /// differential's negative control calls it.
    fn succs_shipped(
        &self,
        a: &Algo,
        s: u32,
        out_s: &mut [u32; MAXSUCC],
        out_l: &mut [u8; MAXSUCC],
    ) -> usize {
        let (pos, ra, rb) = self.dec(s);
        if pos == SAME && self.pend(ra) == M_STAY && self.pend(rb) == M_STAY {
            return 0;
        }
        let mut k = 0usize;
        for actor in 0..2u32 {
            let (me, ot) = if actor == 0 { (ra, rb) } else { (rb, ra) };
            let lab: u8 = if actor == 0 { 1 } else { 2 };
            let mut push = |me2: u32, ot2: u32, npos: u32, k: &mut usize| {
                out_s[*k] = if actor == 0 {
                    self.enc(npos, me2, ot2)
                } else {
                    self.enc(npos, ot2, me2)
                };
                out_l[*k] = lab;
                *k += 1;
            };
            match self.phase(me) {
                P_LOOK => {
                    let mycol = self.color(me);
                    let sp = pos == SAME;
                    let other_moving = self.phase(ot) == P_EMOVE && self.pend(ot) != M_STAY;
                    let mut seen = [0u32; MAXCOLORS];
                    let nseen = self.readable(ot, &mut seen);
                    for &c in seen.iter().take(nseen) {
                        let (nc, mv) = a.get(sp, mycol, c);
                        let p = if sp && !other_moving {
                            M_STAY
                        } else if other_moving && (mv == M_HALF || mv == M_OTHER) {
                            M_MISS
                        } else {
                            mv
                        };
                        push(mk(self.n, P_BCOMP, mycol, nc, p), ot, pos, &mut k);
                    }
                }
                P_BCOMP => push(
                    mk(self.n, P_ECOMP, self.color(me), self.ncol(me), self.pend(me)),
                    ot,
                    pos,
                    &mut k,
                ),
                P_ECOMP => {
                    let c = self.ncol(me);
                    push(mk(self.n, P_BMOVE, c, c, self.pend(me)), ot, pos, &mut k)
                }
                P_BMOVE => push(
                    mk(self.n, P_EMOVE, self.color(me), self.ncol(me), self.pend(me)),
                    ot,
                    pos,
                    &mut k,
                ),
                _ => {
                    let p = self.pend(me);
                    let (npos, ot2) = if p != M_STAY {
                        let (np, nop) = end_move(pos, p, self.pend(ot));
                        (np, ot - (ot % 4) + nop)
                    } else {
                        (pos, ot)
                    };
                    push(
                        mk(self.n, P_LOOK, self.color(me), self.ncol(me), M_STAY),
                        ot2,
                        npos,
                        &mut k,
                    )
                }
            }
        }
        k
    }

    /// `src/bin/fast_check2.rs::Checker::succs`, the corrected relation.
    ///
    /// The obligation it discharges is simulation: for every exact configuration
    /// `c` abstracted by `s` and every exact step `c →ⁱ c'`, some `s' ∈ succs(s)`
    /// with label `i` abstracts `c'`.  Extra successors are free; missing ones
    /// turn a `PASS` into a non-theorem.  `differential` tests exactly that.
    fn succs_corrected(
        &self,
        a: &Algo,
        s: u32,
        out_s: &mut [u32; MAXSUCC],
        out_l: &mut [u8; MAXSUCC],
    ) -> usize {
        let (pos, ra, rb) = self.dec(s);
        // GATHERED, and exactly so: states are normalised, so at `SAME` a
        // pending is STAY iff it is not MISS, and STAY there says "my target is
        // the point we both stand on".
        if pos == SAME && self.pend(ra) != M_MISS && self.pend(rb) != M_MISS {
            return 0;
        }
        let mut k = 0usize;
        for actor in 0..2u32 {
            let (me, ot) = if actor == 0 { (ra, rb) } else { (rb, ra) };
            let lab: u8 = if actor == 0 { 1 } else { 2 };
            let mut push = |me2: u32, ot2: u32, npos: u32, k: &mut usize| {
                out_s[*k] = if actor == 0 {
                    self.enc(npos, me2, ot2)
                } else {
                    self.enc(npos, ot2, me2)
                };
                out_l[*k] = lab;
                *k += 1;
            };
            match self.phase(me) {
                P_LOOK => {
                    let mycol = self.color(me);
                    let sp = pos == SAME;
                    let other_moving = self.phase(ot) == P_EMOVE && self.pend(ot) != M_STAY;
                    let mut seen = [0u32; MAXCOLORS];
                    let nseen = self.readable(ot, &mut seen);
                    // A Look reads one point `p` of the other robot, and that
                    // single `p` decides BOTH which rule fires (`p == pos_i`)
                    // and where the move goes.  Keeping the two together is the
                    // whole repair.
                    for &c in seen.iter().take(nseen) {
                        if !other_moving {
                            // The other robot is at a point, so `p = pos_o` is
                            // forced and `p == pos_i` iff the class is SAME.
                            // Rule, colour and destination are determined: this
                            // step is exact.
                            let (nc, mv) = a.get(sp, mycol, c);
                            let p = if sp || mv == M_STAY { M_STAY } else { mv };
                            push(mk(self.n, P_BCOMP, mycol, nc, p), ot, pos, &mut k);
                            continue;
                        }
                        // In flight: `p` ranges over the segment from `pos_o` to
                        // the other's target, and whether `pos_i` lies on that
                        // segment is NOT a function of the abstract state.  Both
                        // rules are live, in every position class.
                        //
                        // (a) caught at the looker's own position: the co-located
                        //     rule fires and all three moves compute `pos_i`, so
                        //     the pending is STAY whatever the rule says.
                        //     Excluded only when the robots are apart and the
                        //     other is heading for the midpoint, since the
                        //     segment `[pos_o, mid]` misses `pos_i`.
                        if sp || self.pend(ot) != M_HALF {
                            let (nc, _) = a.get(true, mycol, c);
                            push(mk(self.n, P_BCOMP, mycol, nc, M_STAY), ot, pos, &mut k);
                        }
                        // (b) caught anywhere else: the apart rule fires.
                        let (nc, mv) = a.get(false, mycol, c);
                        if mv == M_STAY {
                            push(mk(self.n, P_BCOMP, mycol, nc, M_STAY), ot, pos, &mut k);
                        } else {
                            // Every destination class is concretely reachable;
                            // collapsing them to MISS is what `fast_check` does.
                            // ToOther: `p = pos_o` gives OTHER, `p = mid` gives
                            // HALF, any other point gives MISS.  ToHalf:
                            // `p = pos_o` gives HALF, `p = 2·pos_o − pos_i` gives
                            // OTHER, else MISS — and that reflection lies on the
                            // far side of `pos_o`, so it is on the flight path
                            // only when the other's target is unnameable.
                            let opend = self.pend(ot);
                            let qs: &[u32] = if mv == M_OTHER || opend == M_MISS {
                                &[M_OTHER, M_HALF, M_MISS]
                            } else {
                                &[M_HALF, M_MISS]
                            };
                            for &q in qs {
                                push(mk(self.n, P_BCOMP, mycol, nc, q), ot, pos, &mut k);
                            }
                        }
                    }
                }
                P_BCOMP => push(
                    mk(self.n, P_ECOMP, self.color(me), self.ncol(me), self.pend(me)),
                    ot,
                    pos,
                    &mut k,
                ),
                P_ECOMP => {
                    let c = self.ncol(me);
                    push(mk(self.n, P_BMOVE, c, c, self.pend(me)), ot, pos, &mut k)
                }
                P_BMOVE => push(
                    mk(self.n, P_EMOVE, self.color(me), self.ncol(me), self.pend(me)),
                    ot,
                    pos,
                    &mut k,
                ),
                _ => {
                    let p = self.pend(me);
                    let me2 = mk(self.n, P_LOOK, self.color(me), self.ncol(me), M_STAY);
                    if p == M_STAY {
                        push(me2, ot, pos, &mut k);
                    } else {
                        let (npos, ops, nops) = em_spec(pos, p, self.pend(ot));
                        for &nop in ops.iter().take(nops) {
                            push(me2, ot - (ot % 4) + nop, npos, &mut k);
                        }
                    }
                }
            }
        }
        debug_assert!(k <= MAXSUCC, "{}", format!("successor buffer overrun: {k} > {MAXSUCC}"));
        k
    }

    /// Initial configurations: both robots at a Look with STAY pending, every
    /// colour pair, every position class the relation has.
    fn init_states(&self, a: &Algo) -> Vec<u32> {
        let mut inits = Vec::new();
        let classes: &[u32] = match self.rel {
            Rel::Shipped => &[SAME, NEAR, FAR],
            Rel::Corrected => &[SAME, NEAR],
        };
        for &pos in classes {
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

    /// Render a configuration the way `printConfig()` does in `Types.pml`.
    fn show(&self, s: u32) -> String {
        let (pos, ra, rb) = self.dec(s);
        let one = |r: u32| {
            let (ph, c, nc, p) = (self.phase(r), self.color(r), self.ncol(r), self.pend(r));
            let phase = ["Look", "bCompute", "eCompute", "bMove", "eMove"][ph as usize];
            let pend = ["-", "ToHalf", "ToOther", "MISS"][p as usize];
            if ph == P_ECOMP && nc != c {
                format!("{{{c}->{nc}}} {phase:<8} {pend}")
            } else {
                format!("{{{c}}}     {phase:<8} {pend}")
            }
        };
        let posn = match (self.rel, pos) {
            (Rel::Corrected, SAME) => "SAME",
            (Rel::Corrected, _) => "APART",
            (_, SAME) => "SAME",
            (_, NEAR) => "NEAR",
            (_, _) => "FAR",
        };
        format!("{:<5} | A: {} | B: {}", posn, one(ra), one(rb))
    }

    /// The reachable graph, as an explicit state list.  Not on the hot path.
    fn reachable(&self, a: &Algo) -> Vec<u32> {
        let mut order: Vec<u32> = Vec::new();
        let mut seen: HashSet<u32> = HashSet::new();
        let mut queue = VecDeque::new();
        for s in self.init_states(a) {
            if seen.insert(s) {
                order.push(s);
                queue.push_back(s);
            }
        }
        let mut sbuf = [0u32; MAXSUCC];
        let mut lbuf = [0u8; MAXSUCC];
        while let Some(s) = queue.pop_front() {
            let k = self.succs(a, s, &mut sbuf, &mut lbuf);
            for &w in sbuf.iter().take(k) {
                if seen.insert(w) {
                    order.push(w);
                    queue.push_back(w);
                }
            }
        }
        order
    }

    /// `true` if the algorithm solves rendezvous under this relation: no
    /// reachable SCC holds an activation of A, an activation of B, and a
    /// configuration that is not gathered.
    fn check(&mut self, a: &Algo) -> bool {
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
            let k = self.succs(a, s0, &mut sbuf, &mut lbuf);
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
                        let k = self.succs(a, w, &mut sbuf, &mut lbuf);
                        self.fr_v.push(w);
                        self.fr_i.push(0);
                        self.fr_s.push(sbuf);
                        self.fr_l.push(lbuf);
                        self.fr_n.push(k as u8);
                    } else if self.onstk[w as usize] && self.index[w as usize] < self.low[v as usize]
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
                            let k = self.succs(a, m, &mut sbuf, &mut lbuf);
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
}

// ------------------------------- the differential against the exact model
//
// Verdict-level agreement between two checkers cannot see a missing abstract
// transition: a restriction of the adversary only ever turns `fail` into
// `PASS`, and a `PASS` is believed.  That is how the defect survived three
// campaigns.  So test the simulation relation itself.
//
// For a sampled algorithm, replay a random execution of the EXACT model —
// rational positions, five events per Look-Compute-Move cycle, observation of a
// robot anywhere along its flight, rigid motion — while carrying the SET of
// abstract states compatible with the exact configuration.  Step both sides
// together.  If that set ever empties, some exact transition has no abstract
// counterpart and `PASS` has stopped being a proof.
//
// The compatibility relation is deliberately generous (`MISS` is compatible
// with any target; an apart exact pair abstracts to NEAR *or* FAR in the
// shipped relation), so an empty set is a certain missing transition and never
// an artefact of a tight relation.

/// Exact rational, `d > 0`, always in lowest terms.  Numerator and denominator
/// are capped so the cross-multiplications cannot overflow `i128`; a walk that
/// would exceed the cap is truncated and counted, never silently wrapped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Q {
    n: i128,
    d: i128,
}

const QLIM: i128 = 1 << 60;

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

impl Q {
    fn int(v: i128) -> Q {
        Q { n: v, d: 1 }
    }
    fn mk(n: i128, d: i128) -> Option<Q> {
        if d == 0 {
            return None;
        }
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd(n, d);
        let (n, d) = (n / g, d / g);
        (n.abs() <= QLIM && d <= QLIM).then_some(Q { n, d })
    }
    fn add(self, o: Q) -> Option<Q> {
        Q::mk(
            self.n.checked_mul(o.d)?.checked_add(o.n.checked_mul(self.d)?)?,
            self.d.checked_mul(o.d)?,
        )
    }
    fn sub(self, o: Q) -> Option<Q> {
        self.add(Q { n: -o.n, d: o.d })
    }
    fn scale(self, p: i128, q: i128) -> Option<Q> {
        Q::mk(self.n.checked_mul(p)?, self.d.checked_mul(q)?)
    }
    fn mid(self, o: Q) -> Option<Q> {
        self.add(o)?.scale(1, 2)
    }
    fn le(self, o: Q) -> bool {
        self.n * o.d <= o.n * self.d
    }
}

/// A robot of the exact model.
#[derive(Clone, Copy)]
struct ExactR {
    pos: Q,
    col: u32,
    ncol: u32,
    phase: u32,
    dest: Q,
    land: Q,
}

impl ExactR {
    fn new(pos: Q, col: u32) -> ExactR {
        ExactR { pos, col, ncol: col, phase: P_LOOK, dest: pos, land: pos }
    }
    /// The robot's effective target: where it will be standing once its current
    /// cycle completes, and its own position when it holds no pending move.
    fn target(&self) -> Q {
        match self.phase {
            P_LOOK => self.pos,
            P_EMOVE => self.land,
            _ => self.dest,
        }
    }
    /// The points a Look may report for this robot: its position, or any point
    /// of the flight it is in the middle of.  Returns `(lo, hi, in_flight)`.
    fn visible(&self) -> (Q, Q, bool) {
        if self.phase == P_EMOVE && self.land != self.pos {
            if self.pos.le(self.land) {
                (self.pos, self.land, true)
            } else {
                (self.land, self.pos, true)
            }
        } else {
            (self.pos, self.pos, false)
        }
    }
}

/// `CONSISTENCY` in `Robots.pml`, on the exact side.
fn readable_colours(o: &ExactR, n: u32, light: Light, out: &mut [u32; MAXCOLORS]) -> usize {
    if o.phase == P_ECOMP && o.ncol != o.col {
        match light {
            Light::Regular => {
                out[0] = o.col;
                out[1] = o.ncol;
                return 2;
            }
            Light::Safe => {
                for c in 0..n {
                    out[c as usize] = c;
                }
                return n as usize;
            }
            Light::Atomic => {}
        }
    }
    out[0] = o.col;
    1
}

fn exact_gathered(rs: &[ExactR; 2]) -> bool {
    rs[0].pos == rs[1].pos && rs[0].target() == rs[0].pos && rs[1].target() == rs[1].pos
}

/// Which abstract pendings are compatible with this robot's exact target.
/// `MISS` is always allowed — it is the abstraction's "target unrelated to
/// either robot", and admitting it everywhere only makes the test more
/// permissive, so a refutation found under it is genuine.
fn pend_mask(me: &ExactR, other: &ExactR) -> u8 {
    if me.phase == P_LOOK {
        return 1 << M_STAY;
    }
    let t = me.target();
    let mut m = 1u8 << M_MISS;
    if t == me.pos {
        m |= 1 << M_STAY;
    }
    if t == other.pos {
        m |= 1 << M_OTHER;
    }
    if let (Some(a), Some(b)) = (t.scale(2, 1), me.pos.add(other.pos)) {
        if a == b {
            m |= 1 << M_HALF;
        }
    }
    m
}

/// The tightest abstract pending for an exact robot.  (At `SAME` the first three
/// coincide and `STAY` is returned, which is the normal form `enc` imposes.)
fn exact_pend_class(me: &ExactR, other: &ExactR) -> u32 {
    if me.phase == P_LOOK {
        return M_STAY;
    }
    let t = me.target();
    if t == me.pos {
        M_STAY
    } else if t == other.pos {
        M_OTHER
    } else if matches!((t.scale(2, 1), me.pos.add(other.pos)), (Some(x), Some(y)) if x == y) {
        M_HALF
    } else {
        M_MISS
    }
}

impl Checker {
    /// Is the abstract state `s` a legal abstraction of the exact state `rs`?
    fn compat(&self, rs: &[ExactR; 2], s: u32) -> bool {
        let (pos, ra, rb) = self.dec(s);
        // The shipped relation has a third class that the rigid exact model does
        // not distinguish; allowing an apart pair to abstract to either NEAR or
        // FAR is the generous choice, and generosity is the right direction for
        // a negative control.
        if (pos == SAME) != (rs[0].pos == rs[1].pos) {
            return false;
        }
        for (i, &packed) in [ra, rb].iter().enumerate() {
            let (me, other) = (&rs[i], &rs[1 - i]);
            if self.phase(packed) != me.phase
                || self.color(packed) != me.col
                || self.ncol(packed) != me.ncol
            {
                return false;
            }
            if pend_mask(me, other) & (1 << self.pend(packed)) == 0 {
                return false;
            }
        }
        true
    }
}

#[inline]
fn xorshift(rng: &mut u64) -> u64 {
    *rng ^= *rng << 13;
    *rng ^= *rng >> 7;
    *rng ^= *rng << 17;
    *rng
}

/// Did the replayed executions actually REACH the situations the repair is
/// about?  Without this the differential's zero is a silence: an execution that
/// never catches a robot in flight, and never completes a move the abstraction
/// cannot resolve, agrees with any relation whatsoever.
#[derive(Default, Clone, Copy)]
struct Coverage {
    /// Looks taken while the other robot was in flight
    look_inflight: u64,
    /// ... of those, the two directions defect (1) gets wrong: the other seen AT
    /// the looker's position while the two are APART,
    look_colocated_while_apart: u64,
    /// and seen AWAY from it while the two are TOGETHER.
    look_apart_rule_while_same: u64,
    /// completing moves
    end_moves: u64,
    /// ... of those, the four cells where the vocabulary cannot decide the other
    /// robot's new pending: (SAME,·,·), (APART,HALF,MISS), (APART,MISS,OTHER),
    /// (APART,MISS,MISS)
    em_branch: [u64; 4],
    /// completing moves that separated two robots standing on the same point —
    /// impossible under `end_move`, which cannot leave SAME
    em_left_same: u64,
    /// completing moves that joined them — `end_move` reaches SAME only from
    /// ToOther
    em_reached_same: u64,
}

#[derive(Default, Clone, Copy)]
struct DiffStats {
    algorithms: u64,
    walks: u64,
    events: u64,
    gathered: u64,
    truncated: u64,
    no_init: u64,
    /// EXACT TRANSITIONS WITH NO ABSTRACT COUNTERPART — must be zero
    unmatched: u64,
    /// an abstract state with no successors while the exact state is not
    /// gathered — must be zero
    false_terminal: u64,
    max_succ: usize,
    max_set: usize,
    cov: Coverage,
}

/// One exact event of robot `i`, with every adversary choice drawn at random.
/// Returns the activation label, or `None` if the rationals outgrew `Q`'s cap.
fn exact_step(
    a: &Algo,
    rs: &mut [ExactR; 2],
    i: usize,
    light: Light,
    rng: &mut u64,
    cov: &mut Coverage,
) -> Option<u8> {
    let other = rs[1 - i];
    let apart = rs[0].pos != rs[1].pos;
    if rs[i].phase == P_EMOVE && exact_pend_class(&rs[i], &other) != M_STAY {
        cov.end_moves += 1;
        let (p, op) = (
            exact_pend_class(&rs[i], &other),
            exact_pend_class(&other, &rs[i]),
        );
        if op != M_STAY {
            match (apart, p, op) {
                (false, _, _) => cov.em_branch[0] += 1,
                (_, M_HALF, M_MISS) => cov.em_branch[1] += 1,
                (_, M_MISS, M_OTHER) => cov.em_branch[2] += 1,
                (_, M_MISS, M_MISS) => cov.em_branch[3] += 1,
                _ => {}
            }
        }
        if !apart {
            cov.em_left_same += 1;
        } else if rs[i].target() == other.pos {
            cov.em_reached_same += 1;
        }
    }
    let me = &mut rs[i];
    match me.phase {
        P_LOOK => {
            let mut cbuf = [0u32; MAXCOLORS];
            let nc = readable_colours(&other, a.n, light, &mut cbuf);
            let c = cbuf[(xorshift(rng) % nc as u64) as usize];
            let (lo, hi, inflight) = other.visible();
            if inflight {
                cov.look_inflight += 1;
            }
            let p = if !inflight {
                other.pos
            } else {
                // Every point the abstraction can name, plus generic ones.  The
                // named points are what make the hard cases reachable: the
                // midpoint of the pair turns a ToOther into a ToHalf, and the
                // reflection `2·pos_o − pos_i` turns a ToHalf into a ToOther.
                let span = hi.sub(lo)?;
                let mut cand = [lo; 12];
                let mut k = 0usize;
                let r = 1 + xorshift(rng) % 7;
                // (a plain `for` over the array, not `.into_iter()`: under the
                // 2015 edition that `rustc -O` selects, `array.into_iter()`
                // still auto-refs and would yield references here)
                let points: [Option<Q>; 9] = [
                    Some(lo),
                    Some(hi),
                    lo.mid(hi),
                    me.pos.mid(other.pos),
                    other.pos.scale(2, 1).and_then(|x| x.sub(me.pos)),
                    Some(me.pos),
                    span.scale(1, 4).and_then(|x| lo.add(x)),
                    span.scale(3, 4).and_then(|x| lo.add(x)),
                    span.scale(r as i128, 8).and_then(|x| lo.add(x)),
                ];
                for slot in points {
                    if let Some(q) = slot {
                        if lo.le(q) && q.le(hi) {
                            cand[k] = q;
                            k += 1;
                        }
                    }
                }
                cand[(xorshift(rng) % k as u64) as usize]
            };
            // the observed point decides the rule AND the destination
            let sp = p == me.pos;
            if inflight && sp && apart {
                cov.look_colocated_while_apart += 1;
            }
            if inflight && !sp && !apart {
                cov.look_apart_rule_while_same += 1;
            }
            let (ncol, mv) = a.get(sp, me.col, c);
            me.ncol = ncol;
            me.dest = match mv {
                M_STAY => me.pos,
                M_HALF => me.pos.mid(p)?,
                _ => p,
            };
            me.phase = P_BCOMP;
        }
        P_BCOMP => me.phase = P_ECOMP,
        P_ECOMP => {
            me.col = me.ncol;
            me.phase = P_BMOVE;
        }
        // rigid motion: the robot reaches the point it computed
        P_BMOVE => {
            me.land = me.dest;
            me.phase = P_EMOVE;
        }
        _ => {
            me.pos = me.land;
            me.phase = P_LOOK;
        }
    }
    Some(if i == 0 { 1 } else { 2 })
}

fn show_exact(rs: &[ExactR; 2]) -> String {
    let one = |r: &ExactR| {
        let ph = ["Look", "bCompute", "eCompute", "bMove", "eMove"][r.phase as usize];
        let col = if r.ncol != r.col {
            format!("{{{}->{}}}", r.col, r.ncol)
        } else {
            format!("{{{}}}", r.col)
        };
        let t = r.target();
        format!(
            "x={}/{} {} {:<8} -> {}/{}",
            r.pos.n, r.pos.d, col, ph, t.n, t.d
        )
    };
    format!("A: {} | B: {}", one(&rs[0]), one(&rs[1]))
}

fn diff_report(
    ck: &Checker,
    a: &Algo,
    before: &[ExactR; 2],
    before_set: &[u32],
    after: &[ExactR; 2],
    cand: &[u32],
    actor: usize,
) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "UNMATCHED TRANSITION ({} relation)", ck.rel.name());
    let _ = writeln!(s, "  algorithm : {}", a.code());
    let _ = writeln!(s, "  exact before : {}", show_exact(before));
    let _ = writeln!(s, "  robot {} steps", if actor == 0 { "A" } else { "B" });
    let _ = writeln!(s, "  exact after  : {}", show_exact(after));
    let _ = writeln!(s, "  abstract states that were compatible before:");
    for &x in before_set.iter().take(8) {
        let _ = writeln!(s, "      {}", ck.show(x));
    }
    let _ = writeln!(
        s,
        "  the {} successors they offer, none of which abstracts the exact state after:",
        cand.len()
    );
    for &x in cand.iter().take(8) {
        let _ = writeln!(s, "      {}", ck.show(x));
    }
    s
}

/// Replay `walks` random exact executions of `a` against the abstraction.
#[allow(clippy::too_many_arguments)]
fn differential_one(
    ck: &Checker,
    a: &Algo,
    light: Light,
    walks: usize,
    events: usize,
    rng: &mut u64,
    st: &mut DiffStats,
    report: &mut Option<String>,
) {
    let mut sbuf = [0u32; MAXSUCC];
    let mut lbuf = [0u8; MAXSUCC];
    let inits = ck.init_states(a);
    st.algorithms += 1;
    for _ in 0..walks {
        st.walks += 1;
        // the model's own initial configurations: the robots are apart
        let mut rs = [
            ExactR::new(Q::int(0), (xorshift(rng) % a.n as u64) as u32),
            ExactR::new(Q::int(1), (xorshift(rng) % a.n as u64) as u32),
        ];
        let mut set: Vec<u32> = inits.iter().copied().filter(|&s| ck.compat(&rs, s)).collect();
        if set.is_empty() {
            st.no_init += 1;
            continue;
        }
        for _ in 0..events {
            if exact_gathered(&rs) {
                st.gathered += 1;
                break;
            }
            // a PASS is believed because abstract-terminal means "gathered for
            // ever"; if that is wrong the acceptance condition is wrong too
            for &s in &set {
                if ck.succs(a, s, &mut sbuf, &mut lbuf) == 0 {
                    st.false_terminal += 1;
                    if report.is_none() {
                        *report = Some(format!(
                            "FALSE TERMINAL ({} relation): abstract state {} has no successor \
                             but the robots are not gathered\n  algorithm : {}",
                            ck.rel.name(),
                            ck.show(s),
                            a.code()
                        ));
                    }
                }
            }
            let before = rs;
            let before_set = set.clone();
            let i = (xorshift(rng) % 2) as usize;
            let Some(lab) = exact_step(a, &mut rs, i, light, rng, &mut st.cov) else {
                st.truncated += 1;
                break;
            };
            st.events += 1;
            let mut cand: Vec<u32> = Vec::new();
            for &s in &before_set {
                let k = ck.succs(a, s, &mut sbuf, &mut lbuf);
                st.max_succ = st.max_succ.max(k);
                for j in 0..k {
                    if lbuf[j] == lab && !cand.contains(&sbuf[j]) {
                        cand.push(sbuf[j]);
                    }
                }
            }
            set = cand.iter().copied().filter(|&s| ck.compat(&rs, s)).collect();
            st.max_set = st.max_set.max(set.len());
            if set.is_empty() {
                st.unmatched += 1;
                if report.is_none() {
                    *report = Some(diff_report(ck, a, &before, &before_set, &rs, &cand, i));
                }
                break;
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn differential(
    n: u32,
    class_l: bool,
    light: Light,
    rel: Rel,
    algorithms: u64,
    walks: usize,
    events: usize,
    seed: u64,
    report: &mut Option<String>,
) -> DiffStats {
    let nrules = Algo::nrules(n, class_l);
    let nact = 3 * n;
    let ck = Checker::new(n, light, rel);
    let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut digits = vec![0u32; nrules];
    let mut st = DiffStats::default();
    for _ in 0..algorithms {
        for d in digits.iter_mut() {
            *d = (xorshift(&mut rng) % nact as u64) as u32;
        }
        let a = Algo::from_digits(n, class_l, &digits);
        differential_one(&ck, &a, light, walks, events, &mut rng, &mut st, report);
    }
    st
}

// -------------------------------------------------------------------- jobs

/// How a job enumerates its space.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Source {
    /// the whole model: one digit per guard, `move * n + new_colour`
    Exhaustive,
    /// the cyclic phase rule at this level (implies class L)
    Pattern(Level),
}

/// Which reductions a job applies.  `Reduced` is `fast_check search`'s default
/// (colour-permutation canonical form, then the FSYNC and SSYNC pre-filters);
/// `Unreduced` is its `--all`, which is how the paper's 324 was produced.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reduce {
    Reduced,
    Unreduced,
}

struct Job {
    name: &'static str,
    n: u32,
    class_l: bool,
    light: Light,
    source: Source,
    reduce: Reduce,
    /// what `fast_check` published for this cell, if anything
    published: Option<u64>,
    /// one line for `jobs`
    what: &'static str,
    /// why it needs re-running, or what it is a control for
    why: &'static str,
}

/// The jobs.  Every cell here is one the corrected relation can move; the
/// README's "no re-run needed" table says, with reasons, what is deliberately
/// absent.
const JOBS: &[Job] = &[
    Job {
        name: "n2-classl",
        n: 2,
        class_l: true,
        light: Light::Atomic,
        source: Source::Exhaustive,
        reduce: Reduce::Reduced,
        published: Some(0),
        what: "2 colours, class L, atomic -- 1 296",
        why: "control: trivially small, and the atomic zero is a silence Option R could break",
    },
    Job {
        name: "n2-atomic",
        n: 2,
        class_l: false,
        light: Light::Atomic,
        source: Source::Exhaustive,
        reduce: Reduce::Reduced,
        published: Some(162),
        what: "2 colours, distance-aware, atomic, reduced -- 1 679 616",
        why: "the 162 certified algorithms: every one has co-located rules differing from its apart rules, so every PASS rests on the broken step",
    },
    Job {
        name: "n2-atomic-all",
        n: 2,
        class_l: false,
        light: Light::Atomic,
        source: Source::Exhaustive,
        reduce: Reduce::Unreduced,
        published: Some(324),
        what: "2 colours, distance-aware, atomic, UNREDUCED -- 1 679 616",
        why: "the paper's unreduced 324, and a check that the symmetry reduction is still sound under the corrected relation",
    },
    Job {
        name: "n3-rule",
        n: 3,
        class_l: true,
        light: Light::Regular,
        source: Source::Pattern(Level::Free),
        reduce: Reduce::Reduced,
        published: Some(7),
        what: "3 colours, cyclic phase rule clauses 1-3, regular -- 19 683",
        why: "cheap control; re-derives the 7 and the pipeline counts 9 045 / 2 496",
    },
    Job {
        name: "n3-rule-atomic",
        n: 3,
        class_l: true,
        light: Light::Atomic,
        source: Source::Pattern(Level::Free),
        reduce: Reduce::Reduced,
        published: Some(129),
        what: "3 colours, cyclic phase rule clauses 1-3, atomic -- 19 683",
        why: "cheap control; re-derives the 129",
    },
    Job {
        name: "n3-exhaustive",
        n: 3,
        class_l: true,
        light: Light::Regular,
        source: Source::Exhaustive,
        reduce: Reduce::Reduced,
        published: Some(7),
        what: "3 colours, class L, FULL space, regular -- 387 420 489",
        why: "the 7 are class L, but class L is immune only to the RULE SELECTION; Option R can add solutions anywhere, and the clauses 1-3 restriction is lossless only for the SHIPPED relation (that is what the three-colour census measured)",
    },
    Job {
        name: "n4-opp-regular",
        n: 4,
        class_l: true,
        light: Light::Regular,
        source: Source::Pattern(Level::Opp),
        reduce: Reduce::Reduced,
        published: Some(39182),
        what: "4 colours, cyclic phase rule clauses 1-4, regular -- 6 718 464",
        why: "THE HEADLINE JOB: the 39 182. em_spec and the Look fan-out can remove members, Option R can add them; both directions are live and neither is covered by the class-L argument",
    },
    Job {
        name: "n4-free-regular",
        n: 4,
        class_l: true,
        light: Light::Regular,
        source: Source::Pattern(Level::Free),
        reduce: Reduce::Reduced,
        published: None,
        what: "4 colours, cyclic phase rule clauses 1-3, regular -- 136 048 896",
        why: "CONDITIONAL on n4-opp-regular gaining members: clause 4 was measured to hold of all 39 182 solutions under the SHIPPED relation only, so under the corrected one the clauses 1-4 restriction is no longer known lossless",
    },
    Job {
        name: "n5-opp-regular",
        n: 5,
        class_l: true,
        light: Light::Regular,
        source: Source::Pattern(Level::Opp),
        reduce: Reduce::Reduced,
        published: None,
        what: "5 colours, cyclic phase rule clauses 1-4, regular -- 5 904 900 000",
        why: "OPTIONAL: not a published result, but the control row showing the pipeline returns positives at five colours (133 450 in shard 0/2000). Shard it",
    },
];

fn job_by_name(name: &str) -> Option<&'static Job> {
    JOBS.iter().find(|j| j.name == name)
}

impl Job {
    fn space(&self) -> u64 {
        match self.source {
            Source::Exhaustive => {
                (3 * self.n as u64).pow(Algo::nrules(self.n, self.class_l) as u32)
            }
            Source::Pattern(level) => Algo::pattern_count(self.n, level),
        }
    }
    fn decode(&self, idx: u64, digits: &mut [u32]) -> Algo {
        match self.source {
            Source::Exhaustive => {
                let nact = 3 * self.n as u64;
                let mut v = idx;
                for d in digits.iter_mut() {
                    *d = (v % nact) as u32;
                    v /= nact;
                }
                Algo::from_digits(self.n, self.class_l, digits)
            }
            Source::Pattern(level) => Algo::pattern(self.n, level, idx),
        }
    }
    fn describe(&self) -> String {
        format!(
            "{} colours{}, {}, {}, {} -- {} candidates",
            self.n,
            if self.class_l { " class L" } else { " distance-aware" },
            match self.source {
                Source::Exhaustive => "whole model".to_string(),
                Source::Pattern(l) => format!("cyclic phase rule {}", l.name()),
            },
            self.light.name(),
            match self.reduce {
                Reduce::Reduced => "reduced",
                Reduce::Unreduced => "unreduced",
            },
            self.space()
        )
    }
}

// ----------------------------------------------------------- the search driver

/// Per-chunk tallies.  Summed into [`Counts`] in chunk order so the watermark
/// and the totals can never disagree.
#[derive(Default, Clone)]
struct Partial {
    scanned: u64,
    considered: u64,
    fsync: u64,
    ssync: u64,
    yes_shipped: u64,
    yes_corrected: u64,
    both: u64,
    only_shipped: u64,
    only_corrected: u64,
    /// of the candidates that reached the ASYNC stage, how many actually have a
    /// co-located rule differing from an apart rule
    precondition: u64,
    lines: Vec<String>,
}

impl Partial {
    fn merge(&mut self, o: &Partial) {
        self.scanned += o.scanned;
        self.considered += o.considered;
        self.fsync += o.fsync;
        self.ssync += o.ssync;
        self.yes_shipped += o.yes_shipped;
        self.yes_corrected += o.yes_corrected;
        self.both += o.both;
        self.only_shipped += o.only_shipped;
        self.only_corrected += o.only_corrected;
        self.precondition += o.precondition;
    }
}

const STATE_MAGIC: &str = "campaign_recheck-state 1";

fn build_id() -> &'static str {
    static ID: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    ID.get_or_init(|| {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for b in include_str!("campaign_recheck.rs").bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        format!("{h:016x}")
    })
}

/// Everything a checkpoint must agree with before it may be resumed from.  A
/// rebuilt binary pointed at a finished directory once printed the OLD build's
/// totals as its own result; the source hash is in here so that any edit,
/// including a comment, forces a fresh directory rather than a silent lie.
fn fingerprint(job: &Job, shard: (u64, u64), chunk: u64) -> String {
    format!(
        "build={} job={} n={} classl={} light={} source={:?} reduce={:?} shard={}/{} chunk={}",
        build_id(),
        job.name,
        job.n,
        job.class_l,
        job.light.name(),
        job.source,
        job.reduce,
        shard.0,
        shard.1,
        chunk
    )
}

fn shard_range(space: u64, shard: u64, nshards: u64) -> (u64, u64) {
    let lo = (space as u128 * shard as u128 / nshards as u128) as u64;
    let hi = (space as u128 * (shard + 1) as u128 / nshards as u128) as u64;
    (lo, hi)
}

/// Read a checkpoint, if it is one this configuration may resume from.
/// Returns `(watermark, totals)`.  A state file that does not match is a hard
/// error: continuing from it would mix two runs' numbers.
fn read_state(path: &str, fp: &str) -> Option<(u64, Partial)> {
    let text = fs::read_to_string(path).ok()?;
    let mut lines = text.lines();
    if lines.next() != Some(STATE_MAGIC) {
        eprintln!("{path}: not a campaign_recheck state file -- refusing to resume");
        std::process::exit(2);
    }
    let got = lines.next().unwrap_or("");
    if got != fp {
        eprintln!("{path}: this checkpoint belongs to a different run.");
        eprintln!("  checkpoint : {got}");
        eprintln!("  this run   : {fp}");
        eprintln!("Use a fresh --out directory.");
        std::process::exit(2);
    }
    let mut wm = 0u64;
    let mut p = Partial::default();
    for l in lines {
        let Some((k, v)) = l.split_once('=') else { continue };
        let v: u64 = v.trim().parse().unwrap_or(0);
        match k.trim() {
            "watermark" => wm = v,
            "scanned" => p.scanned = v,
            "considered" => p.considered = v,
            "fsync" => p.fsync = v,
            "ssync" => p.ssync = v,
            "yes_shipped" => p.yes_shipped = v,
            "yes_corrected" => p.yes_corrected = v,
            "both" => p.both = v,
            "only_shipped" => p.only_shipped = v,
            "only_corrected" => p.only_corrected = v,
            "precondition" => p.precondition = v,
            _ => {}
        }
    }
    Some((wm, p))
}

fn write_state(path: &str, fp: &str, wm: u64, p: &Partial) {
    let mut s = String::new();
    let _ = writeln!(s, "{STATE_MAGIC}");
    let _ = writeln!(s, "{fp}");
    let _ = writeln!(s, "watermark={wm}");
    let _ = writeln!(s, "scanned={}", p.scanned);
    let _ = writeln!(s, "considered={}", p.considered);
    let _ = writeln!(s, "fsync={}", p.fsync);
    let _ = writeln!(s, "ssync={}", p.ssync);
    let _ = writeln!(s, "yes_shipped={}", p.yes_shipped);
    let _ = writeln!(s, "yes_corrected={}", p.yes_corrected);
    let _ = writeln!(s, "both={}", p.both);
    let _ = writeln!(s, "only_shipped={}", p.only_shipped);
    let _ = writeln!(s, "only_corrected={}", p.only_corrected);
    let _ = writeln!(s, "precondition={}", p.precondition);
    // write-then-rename, so a kill between the two never leaves a short file
    // that resume would read as a smaller watermark
    let tmp = format!("{path}.tmp");
    if let Err(e) = fs::write(&tmp, s.as_bytes()) {
        let m = format!("cannot write {tmp}: {e}");
        panic!("{}", m);
    }
    if let Err(e) = fs::rename(&tmp, path) {
        let m = format!("cannot rename {tmp} -> {path}: {e}");
        panic!("{}", m);
    }
}

struct RunCfg {
    threads: usize,
    chunk: u64,
    shard: u64,
    nshards: u64,
    out: String,
    max_record: usize,
    quiet: bool,
}

/// Run one job over its shard with BOTH relations, resuming from the checkpoint
/// if there is one.
fn run_job(job: &Job, cfg: &RunCfg) -> Partial {
    let space = job.space();
    let (lo, hi) = shard_range(space, cfg.shard, cfg.nshards);
    let fp = fingerprint(job, (cfg.shard, cfg.nshards), cfg.chunk);
    let _ = fs::create_dir_all(&cfg.out);
    let statep = format!("{}/state-{}-{}.txt", cfg.out, job.name, cfg.shard);
    let resp = format!("{}/yes-{}-{}.txt", cfg.out, job.name, cfg.shard);

    let (start, mut totals) = match read_state(&statep, &fp) {
        Some((wm, p)) => {
            if !cfg.quiet {
                eprintln!("resuming {} shard {} at index {} of [{}, {})", job.name, cfg.shard, wm, lo, hi);
            }
            (wm.max(lo), p)
        }
        None => (lo, Partial::default()),
    };
    if start >= hi {
        if !cfg.quiet {
            eprintln!("{} shard {}/{} already complete", job.name, cfg.shard, cfg.nshards);
        }
        return totals;
    }

    let file = Mutex::new(
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&resp)
            .unwrap_or_else(|e| {
                let m = format!("cannot open {resp}: {e}");
                panic!("{}", m)
            }),
    );
    /// Watermark, totals and the set of finished-but-not-yet-folded chunks, all
    /// under one lock.  They must move together: a watermark that advanced past
    /// a chunk whose tallies were not added is a checkpoint that undercounts,
    /// and an undercount is indistinguishable from a genuinely empty space.
    struct Progress {
        wm: u64,
        totals: Partial,
        pending: std::collections::BTreeMap<u64, Partial>,
    }
    let next_chunk = AtomicU64::new(start);
    let prog = Mutex::new(Progress {
        wm: start,
        totals: totals.clone(),
        pending: Default::default(),
    });
    let overflow = AtomicBool::new(false);
    let nrec = AtomicU64::new(0);
    let t0 = Instant::now();

    thread::scope(|sc| {
        for _ in 0..cfg.threads {
            sc.spawn(|| {
                let mut ck_s = Checker::new(job.n, job.light, Rel::Shipped);
                let mut ck_c = Checker::new(job.n, job.light, Rel::Corrected);
                // the sound regular pre-filter of the safe model: correctness
                // with safe lights implies correctness with regular ones, and
                // the regular check is the cheaper of the two (see `readable`)
                let mut pre_s =
                    (job.light == Light::Safe).then(|| Checker::new(job.n, Light::Regular, Rel::Shipped));
                let mut pre_c = (job.light == Light::Safe)
                    .then(|| Checker::new(job.n, Light::Regular, Rel::Corrected));
                let (perms, inv) = permutations(job.n);
                let mut digits = vec![0u32; Algo::nrules(job.n, job.class_l)];
                loop {
                    let c0 = next_chunk.fetch_add(cfg.chunk, Ordering::Relaxed);
                    if c0 >= hi {
                        break;
                    }
                    let c1 = (c0 + cfg.chunk).min(hi);
                    let mut p = Partial::default();
                    for idx in c0..c1 {
                        p.scanned += 1;
                        let a = job.decode(idx, &mut digits);
                        // the pattern enumeration is already one per symmetry
                        // class, so canonicalising it again would drop solutions
                        if job.reduce == Reduce::Reduced
                            && job.source == Source::Exhaustive
                            && !a.is_canonical(&perms, &inv)
                        {
                            continue;
                        }
                        p.considered += 1;
                        if job.reduce == Reduce::Reduced {
                            if !check_fsync(&a) {
                                continue;
                            }
                            p.fsync += 1;
                            if !check_ssync(&a) {
                                continue;
                            }
                            p.ssync += 1;
                        }
                        if a.distance_aware_in_effect() {
                            p.precondition += 1;
                        }
                        let ys = pre_s.as_mut().map_or(true, |k| k.check(&a)) && ck_s.check(&a);
                        let yc = pre_c.as_mut().map_or(true, |k| k.check(&a)) && ck_c.check(&a);
                        if ys {
                            p.yes_shipped += 1;
                        }
                        if yc {
                            p.yes_corrected += 1;
                        }
                        if ys && yc {
                            p.both += 1;
                        }
                        if ys && !yc {
                            p.only_shipped += 1;
                        }
                        if !ys && yc {
                            p.only_corrected += 1;
                        }
                        if ys || yc {
                            if (nrec.fetch_add(1, Ordering::Relaxed) as usize) < cfg.max_record {
                                let tag = match (ys, yc) {
                                    (true, true) => "BOTH",
                                    (true, false) => "LOST",
                                    (false, true) => "GAINED",
                                    _ => unreachable!(),
                                };
                                p.lines.push(format!("{tag} {}", a.code()));
                            } else {
                                overflow.store(true, Ordering::Relaxed);
                            }
                        }
                    }
                    // flush this chunk's records BEFORE it can move the
                    // watermark: a checkpoint that claims work whose output was
                    // never written is a checkpoint that lies
                    if !p.lines.is_empty() {
                        let mut f = file.lock().unwrap();
                        let mut buf = String::new();
                        for l in &p.lines {
                            let _ = writeln!(buf, "{l}");
                        }
                        if let Err(e) = f.write_all(buf.as_bytes()).and_then(|_| f.flush()) {
                            let m = format!("cannot write {resp}: {e}");
                            panic!("{}", m);
                        }
                        p.lines.clear();
                    }
                    // advance the watermark over the maximal run of finished
                    // chunks, then checkpoint
                    let mut g = prog.lock().unwrap();
                    g.pending.insert(c0, p);
                    let mut moved = false;
                    loop {
                        let w = g.wm;
                        let Some(q) = g.pending.remove(&w) else { break };
                        g.totals.merge(&q);
                        g.wm = (w + cfg.chunk).min(hi);
                        moved = true;
                        if g.wm >= hi {
                            break;
                        }
                    }
                    if moved {
                        let wm = g.wm;
                        write_state(&statep, &fp, wm, &g.totals);
                        if !cfg.quiet {
                            let frac = (wm - lo) as f64 / (hi - lo).max(1) as f64;
                            eprintln!(
                                "  {:>6.2}%  considered={} ssync={} yes(shipped)={} yes(corrected)={} lost={} gained={}  [{:.1}s]",
                                100.0 * frac,
                                g.totals.considered,
                                g.totals.ssync,
                                g.totals.yes_shipped,
                                g.totals.yes_corrected,
                                g.totals.only_shipped,
                                g.totals.only_corrected,
                                t0.elapsed().as_secs_f64()
                            );
                        }
                    }
                }
            });
        }
    });

    // Any chunk left pending means the watermark could not reach it, which can
    // only happen if a chunk never completed.  Refuse to report totals.
    let g = prog.into_inner().unwrap();
    totals = g.totals;
    let leftover = g.pending.len();
    if leftover > 0 {
        eprintln!(
            "INCOMPLETE: {leftover} finished chunks could not be folded into the watermark -- \
             a chunk is missing.  Re-run to resume; do NOT read the totals above."
        );
        std::process::exit(1);
    }
    if overflow.load(Ordering::Relaxed) {
        eprintln!(
            "*** --max-record {} was hit: the COUNTS are exact, the file {resp} is SHORT.",
            cfg.max_record
        );
    }
    totals
}

fn print_job_result(job: &Job, p: &Partial, el: Duration, cfg: &RunCfg) {
    let space = job.space();
    let (lo, hi) = shard_range(space, cfg.shard, cfg.nshards);
    println!();
    println!("job                    : {}", job.name);
    println!("model                  : {}", job.describe());
    println!("shard                  : {}/{}  = [{}, {})", cfg.shard, cfg.nshards, lo, hi);
    println!("candidates scanned     : {}", p.scanned);
    println!("algorithms considered  : {}", p.considered);
    if job.reduce == Reduce::Reduced {
        println!("pass FSYNC             : {}", p.fsync);
        println!("pass SSYNC             : {}", p.ssync);
    }
    println!("  of those, with co-located rules differing from apart rules : {}", p.precondition);
    println!();
    println!("pass ASYNC, SHIPPED relation (`fast_check`)   : {}", p.yes_shipped);
    println!("pass ASYNC, CORRECTED relation (`fast_check2`) : {}", p.yes_corrected);
    println!("  certified by both                           : {}", p.both);
    println!("  LOST   (shipped PASS, corrected fail)       : {}", p.only_shipped);
    println!("  GAINED (shipped fail, corrected PASS)       : {}", p.only_corrected);
    if let Some(pub_) = job.published {
        let full = cfg.nshards == 1;
        if full && p.yes_shipped == pub_ {
            println!();
            println!("published figure {pub_} REPRODUCED by the shipped relation in this binary.");
        } else if full {
            println!();
            println!("*** PROVENANCE FAILURE: the shipped relation gives {} where the published",
                     p.yes_shipped);
            println!("*** figure is {pub_}.  Either this transcription of `fast_check` is not");
            println!("*** faithful, or the published figure came from a different space.");
            println!("*** Nothing else in this run should be believed until that is settled.");
        }
    }
    println!();
    println!("wall                   : {:.1}s on {} thread(s)", el.as_secs_f64(), cfg.threads);
    if p.scanned > 0 {
        println!(
            "rate                   : {:.3} ms per candidate per thread (both relations)",
            1000.0 * el.as_secs_f64() * cfg.threads as f64 / p.scanned as f64
        );
    }
    println!("results                : {}/yes-{}-{}.txt", cfg.out, job.name, cfg.shard);
    println!();
    println!("A PASS under the corrected relation is a proof that the algorithm solves");
    println!("rendezvous in the RIGID model of Option R.  A fail is not a refutation: for");
    println!("that, ask `lasso_check`, which exhibits an execution.");
}

/// Measure a job's real per-candidate cost on a strided sample of its own
/// space, and project the whole job from it.
///
/// Strided, not random, so the sample is reproducible and spread over the space
/// rather than clustered.  **Cost is not uniform across these spaces** --
/// `campaign-cover` measured a 600x spread across apart parts at three colours,
/// and `campaign-dual` measured contiguous five-colour shards 71x apart -- so a
/// projection from any sample is an order of magnitude, not a budget.  Re-run
/// this on the server before committing to anything longer than minutes.
fn probe(job: &Job, samples: u64) -> (f64, Partial) {
    let space = job.space();
    let step = (space / samples.max(1)).max(1);
    let (perms, inv) = permutations(job.n);
    let mut digits = vec![0u32; Algo::nrules(job.n, job.class_l)];
    let mut ck_s = Checker::new(job.n, job.light, Rel::Shipped);
    let mut ck_c = Checker::new(job.n, job.light, Rel::Corrected);
    let mut pre_s = (job.light == Light::Safe).then(|| Checker::new(job.n, Light::Regular, Rel::Shipped));
    let mut pre_c = (job.light == Light::Safe).then(|| Checker::new(job.n, Light::Regular, Rel::Corrected));
    let mut p = Partial::default();
    let t0 = Instant::now();
    for i in 0..samples {
        let idx = (i.wrapping_mul(step)) % space;
        p.scanned += 1;
        let a = job.decode(idx, &mut digits);
        if job.reduce == Reduce::Reduced
            && job.source == Source::Exhaustive
            && !a.is_canonical(&perms, &inv)
        {
            continue;
        }
        p.considered += 1;
        if job.reduce == Reduce::Reduced {
            if !check_fsync(&a) {
                continue;
            }
            p.fsync += 1;
            if !check_ssync(&a) {
                continue;
            }
            p.ssync += 1;
        }
        let ys = pre_s.as_mut().map_or(true, |k| k.check(&a)) && ck_s.check(&a);
        let yc = pre_c.as_mut().map_or(true, |k| k.check(&a)) && ck_c.check(&a);
        p.yes_shipped += ys as u64;
        p.yes_corrected += yc as u64;
        p.only_shipped += (ys && !yc) as u64;
        p.only_corrected += (!ys && yc) as u64;
        // A sample is allowed to disagree, and when it does the operator should
        // see the algorithm, not a count: one exhibited LOST or GAINED settles
        // whether the whole job is worth running.
        if ys != yc && p.lines.len() < 20 {
            p.lines.push(format!("{} {}", if ys { "LOST" } else { "GAINED" }, a.code()));
        }
    }
    (1000.0 * t0.elapsed().as_secs_f64() / samples.max(1) as f64, p)
}

fn fmt_cpu(seconds: f64) -> String {
    if seconds < 90.0 {
        format!("{seconds:.1} CPU-s")
    } else if seconds < 5400.0 {
        format!("{:.1} CPU-min", seconds / 60.0)
    } else if seconds < 86400.0 * 3.0 {
        format!("{:.1} CPU-h", seconds / 3600.0)
    } else {
        format!("{:.1} CPU-days", seconds / 86400.0)
    }
}

fn print_probe(job: &Job, samples: u64, ms: f64, p: &Partial) {
    let space = job.space();
    println!("{}", job.name);
    println!("  {}", job.describe());
    println!("  sample                 : {samples} strided candidates");
    println!(
        "  reached ASYNC          : {} of {} ({:.2}%)",
        p.ssync.max(p.considered * (job.reduce == Reduce::Unreduced) as u64),
        p.scanned,
        100.0 * p.ssync.max(p.considered * (job.reduce == Reduce::Unreduced) as u64) as f64
            / p.scanned.max(1) as f64
    );
    println!("  measured               : {ms:.4} ms per candidate, both relations, 1 thread");
    println!(
        "  PROJECTED WHOLE JOB    : {}  (both relations)",
        fmt_cpu(ms * space as f64 / 1000.0)
    );
    println!(
        "  yes in the sample      : shipped {} corrected {} (lost {}, gained {})",
        p.yes_shipped, p.yes_corrected, p.only_shipped, p.only_corrected
    );
    for l in &p.lines {
        println!("      {l}");
    }
    println!();
}

// ------------------------------------------------------------------ fixtures

/// The seven three-colour class-L regular solutions
/// (`campaign-cover/certified-3col-regular.txt`, `results/yes-3col-regular-L-canonical.txt`).
const SEVEN: [&str; 7] = [
    "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_H1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_O1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_S1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_H1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_O1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_S1_S2_H0",
    "00_01_02_10_11_12_20_21_22__S1_S2_S0_S1_H2_H0_O2_S2_S0",
];

const REG3: &str = "00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0";
/// the same cycle without the overshoot: `(WHITE, RED)` retains its colour
/// instead of jumping two steps -- the model rejects it
const NO_OVERSHOOT: &str = "00_01_02_10_11_12_20_21_22__H1_O0_S0_S1_S2_O1_O2_S2_S0";
const REG4: &str =
    "00_01_02_03_10_11_12_13_20_21_22_23_30_31_32_33__S2_S2_S2_S2_S1_H0_O1_S1_S2_S2_S3_O2_S3_O3_S3_S1";
const REG6: &str = "00_01_02_03_04_05_10_11_12_13_14_15_20_21_22_23_24_25_\
30_31_32_33_34_35_40_41_42_43_44_45_50_51_52_53_54_55__\
H1_S0_O0_S0_S0_S0_S2_S2_S2_S2_S2_S2_S2_S2_S3_S2_O2_S2_\
S4_S4_S4_S4_S4_S4_O4_S4_S4_S4_S5_S4_S0_S0_S0_S0_S0_S0";
/// Her2Cols: two colours, solves ASYNC with atomic lights but not regular ones
const HER2: &str = "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_S1_S1_S0_O1_H0";

const WGUARDS: &str = "00s_01s_02s_10s_11s_12s_20s_21s_22s_\
00d_01d_02d_10d_11d_12d_20d_21d_22d__";

/// The six three-colour distance-aware algorithms `fast_check` certifies and
/// `lasso_check` refutes, its refutations validated independently by
/// `scripts/check_certificate_n.py` (6 of 6).
/// `campaign-cover/fast-check-unsound-witnesses.json`.
const WITNESSES: [&str; 6] = [
    "H0_H0_S1_S2_O1_S0_H2_H0_O2_S1_O0_O0_S1_H2_O0_S2_S2_H0",
    "O0_H0_S1_O1_O0_H1_S1_H2_O2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
    "S0_O0_S1_H1_H1_S0_H2_H0_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
    "S0_S0_S1_S1_S0_S1_S1_S2_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
    "S2_H0_S1_S1_H1_H0_S2_S0_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
    "S2_O0_S1_H1_S1_S1_S2_O0_H2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
];

/// Nine more, found later.  `campaign-cover/fast-check-unsound-witnesses-extra.json`.
const WITNESSES_EXTRA: [&str; 9] = [
    "H1_O1_H2_H1_H1_H1_O2_O0_H0_S1_S0_S0_O1_H2_S0_O2_S2_S0",
    "H2_O1_O1_H0_S1_O1_H0_H0_S1_S1_S0_S0_O1_H2_S0_O2_S2_S0",
    "H2_O2_H2_H1_H0_H1_S2_H2_H2_S1_S2_O1_S1_S2_O1_O2_S2_H0",
    "H2_O2_H2_S1_S0_O1_O1_S0_S1_S1_S0_S0_O1_S2_O1_H1_S2_H0",
    "O1_H2_H0_O1_S2_S1_S1_S2_H2_S1_S0_S0_O1_S2_S0_O1_S2_H0",
    "O1_O2_H0_H1_O2_S1_S1_H2_H1_S1_S0_S0_O1_H2_O1_S1_S2_H0",
    "S0_H2_H2_O0_O0_O0_H2_H2_S2_S1_S2_S0_S1_S2_S0_O2_O2_H0",
    "S0_O0_O0_H1_O0_H2_O2_S2_O2_S1_S1_S1_S1_H2_S1_O2_O0_O0",
    "S2_S0_O1_S1_S0_O1_S2_S0_H1_S1_H0_S0_O2_S2_O1_O2_S2_H0",
];

fn witness_code(act: &str) -> String {
    format!("{WGUARDS}{act}")
}

// ------------------------------------------------------------------ selftest

struct T {
    pass: u64,
    fail: u64,
    notes: Vec<String>,
}

impl T {
    fn new() -> T {
        T { pass: 0, fail: 0, notes: Vec::new() }
    }
    fn ok(&mut self, cond: bool, what: &str) {
        if cond {
            self.pass += 1;
            println!("  ok     {what}");
        } else {
            self.fail += 1;
            println!("  FAILED {what}");
        }
    }
    fn note(&mut self, s: String) {
        println!("  ..     {s}");
        self.notes.push(s);
    }
}

fn verdict(n: u32, class_l: bool, light: Light, rel: Rel, code: &str) -> bool {
    let a = Algo::parse(n, class_l, code).unwrap_or_else(|e| {
        let m = format!("bad fixture {code}: {e}");
        panic!("{}", m)
    });
    Checker::new(n, light, rel).check(&a)
}

fn selftest(full: bool) -> i32 {
    let t0 = Instant::now();
    let mut t = T::new();
    println!("campaign_recheck selftest  (build {})", build_id());
    println!();

    // ---------------------------------------------------------------- parser
    println!("-- code strings round-trip (a mis-parse would silently check a different algorithm)");
    {
        let mut all_ok = true;
        for (code, n, cl) in [(REG3, 3u32, true), (REG4, 4, true), (REG6, 6, true), (HER2, 2, false)] {
            match Algo::parse(n, cl, code) {
                Ok(a) => all_ok &= a.code() == code,
                Err(_) => all_ok = false,
            }
        }
        for c in SEVEN.iter() {
            all_ok &= Algo::parse(3, true, c).map(|a| a.code() == *c).unwrap_or(false);
        }
        for w in WITNESSES.iter().chain(WITNESSES_EXTRA.iter()) {
            let c = witness_code(w);
            all_ok &= Algo::parse(3, false, &c).map(|a| a.code() == c).unwrap_or(false);
        }
        t.ok(all_ok, "every fixture parses and prints back identically");
        t.ok(Algo::parse(3, true, "00_01__S0_S0").is_err(), "a short code is rejected, not padded");
        t.ok(Algo::parse(2, false, HER2).is_ok() && Algo::parse(2, true, HER2).is_err(),
             "a distance-aware code is refused by the class-L parser");
    }

    // -------------------------------------------------- END_MOVE simulation
    println!();
    println!("-- END_MOVE: `end_move`'s single outcome must lie inside `em_spec`'s set");
    {
        // The simulation obligation at END_MOVE reduced to a finite table.  The
        // domain is the normalised one the corrected relation actually reaches:
        // at SAME a pending is STAY or MISS.
        let mut ok = true;
        let mut cells = 0;
        for pos in [SAME, NEAR] {
            for p in [M_HALF, M_OTHER, M_MISS] {
                for op in [M_STAY, M_HALF, M_OTHER, M_MISS] {
                    if pos == SAME && (p != M_MISS || (op != M_STAY && op != M_MISS)) {
                        continue; // not a normalised state
                    }
                    cells += 1;
                    let (np_d, nop_d) = end_move(pos, p, op);
                    let (np_s, set, k) = em_spec(pos, p, op);
                    // `end_move` keeps three classes; compare on the two the
                    // corrected relation has, mapping FAR onto apart
                    let same_class = (np_d == SAME) == (np_s == SAME);
                    if !same_class || !set[..k].contains(&nop_d) {
                        ok = false;
                        println!(
                            "    cell (pos={pos}, p={p}, op={op}): end_move -> ({np_d},{nop_d}), \
                             em_spec -> ({np_s},{:?})",
                            &set[..k]
                        );
                    }
                }
            }
        }
        t.ok(ok && cells > 0, &format!("all {cells} normalised END_MOVE cells simulate"));
        // and the branching is real, not decorative
        let widest = {
            let mut w = 0;
            for pos in [SAME, NEAR] {
                for p in [M_HALF, M_OTHER, M_MISS] {
                    for op in [M_STAY, M_HALF, M_OTHER, M_MISS] {
                        w = w.max(em_spec(pos, p, op).2);
                    }
                }
            }
            w
        };
        t.ok(widest == 3, &format!("`em_spec`'s widest cell offers {widest} pendings (expect 3)"));
        t.ok(
            em_spec(NEAR, M_HALF, M_HALF) == (NEAR, [M_OTHER, 0, 0], 1),
            "the one cell `end_move` got right (HALF/HALF -> OTHER) is still deterministic",
        );
    }

    // --------------------------------------------------------- ground truths
    println!();
    println!("-- ground truths under the CORRECTED relation");
    {
        let mut n_ok = 0;
        for c in SEVEN.iter() {
            if verdict(3, true, Light::Regular, Rel::Corrected, c) {
                n_ok += 1;
            }
        }
        t.ok(n_ok == 7, &format!("the seven three-colour class-L solutions: {n_ok}/7 PASS"));
        t.ok(verdict(3, true, Light::Regular, Rel::Corrected, REG3), "Reg3 regular PASS");
        t.ok(!verdict(3, true, Light::Safe, Rel::Corrected, REG3), "Reg3 safe fail");
        t.ok(!verdict(3, true, Light::Regular, Rel::Corrected, NO_OVERSHOOT),
             "the no-overshoot variant fails");
        t.ok(verdict(4, true, Light::Regular, Rel::Corrected, REG4), "Reg4 regular PASS");
        t.ok(!verdict(4, true, Light::Safe, Rel::Corrected, REG4), "Reg4 safe fail");
        t.ok(verdict(6, true, Light::Regular, Rel::Corrected, REG6), "Reg6 regular PASS");
        t.ok(verdict(2, false, Light::Atomic, Rel::Corrected, HER2), "Her2Cols atomic PASS");
        t.ok(!verdict(2, false, Light::Regular, Rel::Corrected, HER2), "Her2Cols regular fail");
    }

    // ------------------------------------------------- the unsound witnesses
    println!();
    println!("-- the witnesses: the corrected relation must refute them, the shipped one must not");
    {
        let (mut nc, mut ns) = (0, 0);
        for w in WITNESSES.iter() {
            let c = witness_code(w);
            if !verdict(3, false, Light::Regular, Rel::Corrected, &c) {
                nc += 1;
            }
            if verdict(3, false, Light::Regular, Rel::Shipped, &c) {
                ns += 1;
            }
        }
        t.ok(nc == 6, &format!("the six witnesses are refuted: {nc}/6 fail"));
        // The positive control for the transcription: if the shipped relation in
        // THIS binary did not reproduce the defect, it would not be `fast_check`
        // and no published number re-derived from it would mean anything.
        t.ok(ns == 6, &format!("the SHIPPED relation still certifies them: {ns}/6 PASS (the defect, reproduced here)"));
        let mut ne = 0;
        for w in WITNESSES_EXTRA.iter() {
            if !verdict(3, false, Light::Regular, Rel::Corrected, &witness_code(w)) {
                ne += 1;
            }
        }
        t.ok(ne == 9, &format!("the nine later witnesses are refuted: {ne}/9 fail"));
    }

    // --------------------------------------------------- successor bound
    println!();
    println!("-- the successor buffer bound, checked against real reachable graphs");
    {
        let mut worst = 0usize;
        let mut nstates = 0usize;
        let mut ok = true;
        let cases: Vec<(String, u32, bool, Light)> = vec![
            (REG3.to_string(), 3, true, Light::Regular),
            (REG3.to_string(), 3, true, Light::Safe),
            (REG4.to_string(), 4, true, Light::Regular),
            (witness_code(WITNESSES[0]), 3, false, Light::Regular),
            (witness_code(WITNESSES[3]), 3, false, Light::Safe),
        ];
        for (code, n, cl, light) in &cases {
            let a = Algo::parse(*n, *cl, code).unwrap();
            let ck = Checker::new(*n, *light, Rel::Corrected);
            let (mut sb, mut lb) = ([0u32; MAXSUCC], [0u8; MAXSUCC]);
            for s in ck.reachable(&a) {
                nstates += 1;
                let k = ck.succs(&a, s, &mut sb, &mut lb);
                worst = worst.max(k);
                if k > MAXSUCC {
                    ok = false;
                }
                // and the normal form, which is what makes GATHERED exact
                let (pos, ra, rb) = ck.dec(s);
                if pos >= 2 {
                    ok = false;
                }
                if pos == SAME {
                    for r in [ra, rb] {
                        if ck.pend(r) != M_STAY && ck.pend(r) != M_MISS {
                            ok = false;
                        }
                    }
                }
            }
        }
        t.ok(ok, &format!("over {nstates} reachable states: FAR absent, states normalised, no overrun"));
        t.note(format!("widest successor set seen: {worst} (bound {MAXSUCC})"));
    }

    // ----------------------------------------------------- light containment
    println!();
    println!("-- Certified(safe) subseteq Certified(regular) subseteq Certified(atomic)");
    {
        // Structural: the light model is read at exactly one site (`readable`)
        // and only widens the colours a Look may return, so the safe graph
        // contains the regular one edge for edge from the same initial states.
        // That is the reason the safe column never needs a sweep of its own --
        // it is the regular winners, re-verified.  Measured here rather than
        // argued, over the three-colour rule space (which is where the PASSes
        // are: uniform draws from the class-L space essentially never pass, and
        // a containment check with no PASS on either side is vacuous).
        let mut bad = 0;
        let (mut na, mut nr, mut ns) = (0u64, 0u64, 0u64);
        for rel in [Rel::Shipped, Rel::Corrected] {
            let mut ca = Checker::new(3, Light::Atomic, rel);
            let mut cr = Checker::new(3, Light::Regular, rel);
            let mut cs = Checker::new(3, Light::Safe, rel);
            for i in 0..Algo::pattern_count(3, Level::Free) {
                let a = Algo::pattern(3, Level::Free, i);
                let (s, r, at) = (cs.check(&a), cr.check(&a), ca.check(&a));
                na += at as u64;
                nr += r as u64;
                ns += s as u64;
                if (s && !r) || (r && !at) {
                    bad += 1;
                }
            }
        }
        t.ok(bad == 0, &format!("the whole 3-colour rule space x both relations: {bad} containment violations"));
        t.note(format!("PASS counts over the two relations: atomic {na}, regular {nr}, safe {ns}"));
        // Be exact about which half of the inclusion was exercised.
        t.ok(nr > 0 && na > nr, "regular subseteq atomic is exercised non-vacuously (and strict)");
        if ns == 0 {
            t.note(
                "safe subseteq regular is VACUOUS here, and cannot be otherwise: no safe-light \
rendezvous algorithm is known to exist at any palette size (open question 1 of [DHTW23]). \
The inclusion rests on the structural argument above, not on this measurement."
                    .to_string(),
            );
        }
    }

    // --------------------------------------------------------- the differential
    println!();
    println!("-- the differential: every exact transition must have an abstract counterpart");
    {
        let cells: [(Light, bool, &str); 4] = [
            (Light::Regular, false, "regular, distance-aware"),
            (Light::Regular, true, "regular, class L"),
            (Light::Atomic, false, "atomic, distance-aware"),
            (Light::Safe, false, "safe, distance-aware"),
        ];
        let nalg = if full { 1200 } else { 300 };
        for (light, class_l, label) in cells {
            let mut rep = None;
            let st = differential(3, class_l, light, Rel::Corrected, nalg, 6, 120, 7, &mut rep);
            let clean = st.unmatched == 0
                && st.false_terminal == 0
                && st.no_init == 0
                && st.truncated == 0
                && st.max_succ <= MAXSUCC;
            let c = st.cov;
            // Without coverage the zero above is a silence: an execution that
            // never catches a robot in flight agrees with any relation at all.
            let covered = c.look_colocated_while_apart > 0
                && c.look_apart_rule_while_same > 0
                && c.em_left_same > 0
                && c.em_reached_same > 0
                && c.em_branch.iter().all(|&x| x > 0);
            t.ok(clean, &format!("{label}: {} events, 0 unmatched, 0 false terminals", st.events));
            t.ok(covered, &format!("{label}: coverage non-vacuous"));
            t.note(format!(
                "{label}: in-flight Looks {} (at the looker's position while apart {}, away from it while together {}); \
completing moves {} (undecidable cells {}/{}/{}/{}, separating {}, joining {})",
                c.look_inflight, c.look_colocated_while_apart, c.look_apart_rule_while_same,
                c.end_moves, c.em_branch[0], c.em_branch[1], c.em_branch[2], c.em_branch[3],
                c.em_left_same, c.em_reached_same
            ));
            if let Some(r) = rep {
                println!("{r}");
            }
        }
    }

    // ------------------------------------- the negative control, and class L
    println!();
    println!("-- NEGATIVE CONTROL: the same differential against the SHIPPED relation");
    {
        // Without this, every zero above is a silence.  And the class-L cell is
        // the measurement that decides whether the published class-L results are
        // exposed: if the shipped relation is unsound on class-L algorithms too,
        // then `the 39 182 are class L, so they are immune` is false.
        for (class_l, label) in [(false, "distance-aware"), (true, "class L")] {
            let mut rep = None;
            let st = differential(3, class_l, Light::Regular, Rel::Shipped, 300, 6, 120, 7, &mut rep);
            let caught = st.unmatched > 0 || st.false_terminal > 0;
            t.ok(
                caught,
                &format!(
                    "{label}: the shipped relation is caught ({} unmatched, {} false terminals in {} events)",
                    st.unmatched, st.false_terminal, st.events
                ),
            );
            if class_l {
                t.note(format!(
                    "CLASS L IS NOT IMMUNE: {} unmatched transitions on class-L algorithms. \
The rule table is the same object on both branches, but the step is not.",
                    st.unmatched
                ));
            }
            if let Some(r) = rep {
                for (i, l) in r.lines().enumerate() {
                    if i < 14 {
                        println!("    {l}");
                    }
                }
            }
        }
    }

    // ---------------------------------------------------- decoder / enumeration
    println!();
    println!("-- the cyclic phase decoder is a bijection onto what `pattern_count` claims");
    {
        let mut ok = true;
        for (n, level, want) in [(3u32, Level::Free, 19683u64), (3, Level::Strict, 729)] {
            let c = Algo::pattern_count(n, level);
            let mut seen: HashSet<String> = HashSet::new();
            for i in 0..c {
                seen.insert(Algo::pattern(n, level, i).code());
            }
            ok &= c == want && seen.len() as u64 == c;
            t.note(format!("n={n} {}: {c} indices, {} distinct algorithms", level.name(), seen.len()));
        }
        t.ok(ok, "n=3 free and strict: index count = distinct algorithms = published size");
        t.ok(Algo::pattern_count(4, Level::Opp) == 6_718_464,
             "n=4 clauses 1-4 space is 6 718 464");
        t.ok(Algo::pattern_count(4, Level::Free) == 136_048_896,
             "n=4 clauses 1-3 space is 136 048 896");
        t.ok(Algo::pattern_count(5, Level::Opp) == 5_904_900_000,
             "n=5 clauses 1-4 space is 5 904 900 000");
        t.ok(Algo::pattern_count(5, Level::Free) == 10_896_201_253_125,
             "n=5 clauses 1-3 space is 10 896 201 253 125");
        // clause 4 is vacuous at three colours
        t.ok(Algo::opposite_pairs(3).is_empty() && Algo::opposite_pairs(4).len() == 2,
             "opposite pairs: none at n=3, two at n=4");
    }

    // ------------------------------------------- small exhaustive re-derivations
    println!();
    println!("-- small spaces, both relations, end to end");
    let mut n3_rate_ms = 0.0f64;
    let mut n3_ssync = 0u64;
    {
        let cfg = RunCfg {
            threads: 1,
            chunk: 1 << 14,
            shard: 0,
            nshards: 1,
            out: std::env::temp_dir().join(format!("crk-selftest-{}", std::process::id()))
                .to_string_lossy().into_owned(),
            max_record: 100000,
            quiet: true,
        };
        let _ = fs::remove_dir_all(&cfg.out);
        for name in ["n2-classl", "n3-rule", "n3-rule-atomic"] {
            let job = job_by_name(name).unwrap();
            let t1 = Instant::now();
            let p = run_job(job, &cfg);
            let el = t1.elapsed().as_secs_f64();
            let want = job.published.unwrap();
            t.ok(
                p.yes_shipped == want,
                &format!(
                    "{name}: shipped relation reproduces the published {want} (got {})",
                    p.yes_shipped
                ),
            );
            t.note(format!(
                "{name}: considered {} fsync {} ssync {} | shipped {} corrected {} (lost {}, gained {}) in {el:.2}s",
                p.considered, p.fsync, p.ssync, p.yes_shipped, p.yes_corrected,
                p.only_shipped, p.only_corrected
            ));
            if name == "n3-rule" {
                t.ok(
                    p.considered == 19683 && p.fsync == 9045 && p.ssync == 2496,
                    &format!(
                        "3-colour rule pipeline: considered {} (19683), FSYNC {} (9045), SSYNC {} (2496)",
                        p.considered, p.fsync, p.ssync
                    ),
                );
                n3_rate_ms = 1000.0 * el / p.scanned.max(1) as f64;
                n3_ssync = p.ssync;
                // Resume is the mode the checkpointing exists for, and a resume
                // that re-reports is how a half-done campaign once presented as
                // a finished one.  Re-running must give the same totals and
                // scan nothing.
                let p2 = run_job(job, &cfg);
                t.ok(
                    p2.scanned == p.scanned
                        && p2.yes_shipped == p.yes_shipped
                        && p2.yes_corrected == p.yes_corrected,
                    "a finished shard re-reports its totals from the checkpoint instead of going quiet",
                );
            }
        }
        // ... and a checkpoint from a different configuration must be refused,
        // not mixed in.  (Checked by reading it back under a wrong fingerprint;
        // `read_state` exits the process on mismatch, so this checks the file
        // carries the fingerprint at all.)
        let statep = format!("{}/state-n3-rule-0.txt", cfg.out);
        let text = fs::read_to_string(&statep).unwrap_or_default();
        let job = job_by_name("n3-rule").unwrap();
        t.ok(
            text.lines().nth(1) == Some(fingerprint(job, (0, 1), 1 << 14).as_str())
                && text.contains(build_id()),
            "the checkpoint records the build and the full configuration",
        );
        let _ = fs::remove_dir_all(&cfg.out);
    }

    // ------------------------------------------------------------ throughput
    println!();
    println!("-- measured throughput (every cost in README.md is derived from these three)");
    {
        // 1. The end-to-end pipeline rate, from the n=3 rule job just run: the
        //    only figure here that is a whole job rather than a probe.
        t.note(format!(
            "n=3 rule, whole pipeline, both relations, 1 thread: {n3_rate_ms:.4} ms per candidate \
({n3_ssync} of 19683 reached the ASYNC stage)"
        ));

        // 2. The pre-filters alone, which decide the cost of the candidates that
        //    never reach a checker.  Probed on the rule space at n=3 and n=4.
        for n in [3u32, 4] {
            let level = if n == 3 { Level::Free } else { Level::Opp };
            let space = Algo::pattern_count(n, level);
            let reps = 4000u64;
            let step = (space / reps).max(1);
            let t1 = Instant::now();
            let (mut nf, mut nsy) = (0u64, 0u64);
            for i in 0..reps {
                let a = Algo::pattern(n, level, (i * step) % space);
                if check_fsync(&a) {
                    nf += 1;
                    if check_ssync(&a) {
                        nsy += 1;
                    }
                }
            }
            t.note(format!(
                "n={n} {} rule, FSYNC+SSYNC filters only: {:.4} ms per candidate ({nf}/{reps} pass FSYNC, {nsy} pass SSYNC)",
                level.name(),
                1000.0 * t1.elapsed().as_secs_f64() / reps as f64
            ));
        }

        // 3. The ASYNC checkers on the candidates that actually reach them --
        //    the SSYNC survivors, which are harder than a uniform draw and are
        //    what a job's cost is really made of.  A few thousand draws, no
        //    search: the n=4 spaces are never enumerated here.
        for n in [3u32, 4] {
            let level = if n == 3 { Level::Free } else { Level::Opp };
            let space = Algo::pattern_count(n, level);
            let want = 400usize;
            let mut survivors: Vec<Algo> = Vec::new();
            let mut i = 0u64;
            let step = (space / 20000).max(1);
            while survivors.len() < want && i < 20000 {
                let a = Algo::pattern(n, level, (i * step) % space);
                if check_fsync(&a) && check_ssync(&a) {
                    survivors.push(a);
                }
                i += 1;
            }
            if survivors.is_empty() {
                continue;
            }
            for rel in [Rel::Shipped, Rel::Corrected] {
                let mut ck = Checker::new(n, Light::Regular, rel);
                let t1 = Instant::now();
                let mut acc = 0u64;
                for a in &survivors {
                    if ck.check(a) {
                        acc += 1;
                    }
                }
                t.note(format!(
                    "n={n} {} rule, ASYNC regular on {} SSYNC survivors, {} relation: {:.4} ms each ({acc} PASS)",
                    level.name(),
                    survivors.len(),
                    rel.name(),
                    1000.0 * t1.elapsed().as_secs_f64() / survivors.len() as f64
                ));
            }
        }

        // 4. And the distance-aware rate, which is what a disjointness run costs.
        {
            let mut digits = vec![0u32; Algo::nrules(3, false)];
            let mut rng = 99u64;
            for rel in [Rel::Shipped, Rel::Corrected] {
                let mut ck = Checker::new(3, Light::Regular, rel);
                let mut r2 = rng;
                let t1 = Instant::now();
                for _ in 0..3000 {
                    for d in digits.iter_mut() {
                        *d = (xorshift(&mut r2) % 9) as u64 as u32;
                    }
                    let a = Algo::from_digits(3, false, &digits);
                    ck.check(&a);
                }
                t.note(format!(
                    "n=3 distance-aware, uniform draws, {} relation: {:.4} ms each",
                    rel.name(),
                    1000.0 * t1.elapsed().as_secs_f64() / 3000.0
                ));
            }
            rng = rng.wrapping_add(0);
            let _ = rng;
        }

        for n in [3u32, 4, 5] {
            t.note(format!(
                "working memory at n={n}: shipped {:.2} MB, corrected {:.2} MB per thread",
                Checker::footprint(n, Rel::Shipped) as f64 / 1e6,
                Checker::footprint(n, Rel::Corrected) as f64 / 1e6
            ));
        }
    }

    println!();
    println!("================================================================");
    println!("selftest: {} ok, {} FAILED, {:.1}s", t.pass, t.fail, t0.elapsed().as_secs_f64());
    if t.fail > 0 {
        println!();
        println!("DO NOT LAUNCH.  A failure here means either the transcription of one of the");
        println!("two relations is wrong, or the repair does not do what it claims.  Either way");
        println!("nothing this binary computes would mean anything.");
        1
    } else {
        println!();
        println!("Note what a clean selftest does and does not say.  It says the two relations");
        println!("are transcribed faithfully (the shipped one still shows the defect), that the");
        println!("corrected one simulated every exact transition replayed, and that the");
        println!("replaying actually reached the situations the repair is about.  It does NOT");
        println!("prove the simulation holds in general -- no finite sample does.");
        0
    }
}

// ----------------------------------------------------------------------- CLI

fn usage() -> ! {
    eprintln!(
        "campaign_recheck -- re-run, with the corrected abstraction, what the\n\
         `fast_check` unsoundness can have touched.  Build: rustc -O -o campaign_recheck campaign_recheck.rs\n\
\n\
USAGE\n\
  campaign_recheck selftest [--full]\n\
        The controls.  run.sh gates every job on this.  `--full` widens the\n\
        differential.  Nothing else should be run on a build that fails it.\n\
\n\
  campaign_recheck jobs\n\
        The job table: what each job re-derives, its space, and why it is here.\n\
\n\
  campaign_recheck probe [<name>] [--samples K]
        Measure each job's real per-candidate cost on a strided sample of its
        own space and project the whole job from it.  Run this before
        committing to anything longer than minutes.

  campaign_recheck job <name> [--shard i/N] [--threads t] [--out DIR]\n\
                             [--chunk K] [--max-record M]\n\
        Run one job over a contiguous shard with BOTH relations in one pass.\n\
        Resumable: re-running the same command in the same directory picks up\n\
        at the checkpoint.  A checkpoint written by a different build, job,\n\
        shard count or chunk size is refused rather than mixed in.\n\
\n\
  campaign_recheck audit --out DIR [--shards N] [--job name]\n\
        Re-read the checkpoints and say whether the shards cover the space.\n\
\n\
  campaign_recheck list -n N [-L] [--light L] [--relation shipped|corrected]\n\
        Code strings on stdin, `PASS <code>` / `fail <code>` on stdout.  Same\n\
        interface as `lasso_check list`, so the two can be joined on a\n\
        population -- that is how YES/NO disjointness is measured.\n\
\n\
  campaign_recheck draw -n N [-L] --algorithms K [--seed S] [--apart-from FILE]\n\
        Emit K drawn code strings, for feeding both checkers the same\n\
        population.  With --apart-from, the apart halves are taken in turn from\n\
        that file (one code per line) and only the co-located halves are drawn,\n\
        which is how the hard three-colour population is built.\n\
\n\
  campaign_recheck differential [-n N] [-L] [--light L] [--relation R]\n\
                               [--algorithms K] [--walks W] [--events E] [--seed S]\n\
        The simulation test on its own, at whatever scale.\n\
\n\
  campaign_recheck verify -n N [-L] [--light L] <code>\n\
        One algorithm, both relations, side by side.\n"
    );
    std::process::exit(2);
}

struct Args {
    rest: Vec<String>,
}

impl Args {
    fn new(v: Vec<String>) -> Args {
        Args { rest: v }
    }
    fn flag(&mut self, name: &str) -> bool {
        if let Some(i) = self.rest.iter().position(|x| x == name) {
            self.rest.remove(i);
            true
        } else {
            false
        }
    }
    fn opt(&mut self, name: &str) -> Option<String> {
        if let Some(i) = self.rest.iter().position(|x| x == name) {
            if i + 1 >= self.rest.len() {
                eprintln!("{name} needs a value");
                std::process::exit(2);
            }
            let v = self.rest.remove(i + 1);
            self.rest.remove(i);
            Some(v)
        } else {
            None
        }
    }
    fn num<T: std::str::FromStr>(&mut self, name: &str, dflt: T) -> T {
        match self.opt(name) {
            None => dflt,
            Some(v) => v.parse().unwrap_or_else(|_| {
                eprintln!("{name}: cannot parse \"{v}\"");
                std::process::exit(2);
            }),
        }
    }
    /// Anything left that starts with `-` is a typo, and a typo that is silently
    /// ignored is a run with different settings than the operator believes.
    fn finish(&self) -> Vec<String> {
        for a in &self.rest {
            if a.starts_with('-') {
                eprintln!("unknown option: {a}");
                std::process::exit(2);
            }
        }
        self.rest.clone()
    }
}

fn parse_shard(s: &str) -> (u64, u64) {
    let Some((a, b)) = s.split_once('/') else {
        eprintln!("--shard wants i/N, got \"{s}\"");
        std::process::exit(2);
    };
    let (i, n): (u64, u64) = match (a.parse(), b.parse()) {
        (Ok(i), Ok(n)) => (i, n),
        _ => {
            eprintln!("--shard wants i/N, got \"{s}\"");
            std::process::exit(2);
        }
    };
    if n == 0 || i >= n {
        eprintln!("--shard {i}/{n} is out of range");
        std::process::exit(2);
    }
    (i, n)
}

fn default_threads() -> usize {
    std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1)
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    if argv.is_empty() {
        usage();
    }
    let mode = argv[0].clone();
    let mut args = Args::new(argv[1..].to_vec());

    match mode.as_str() {
        "selftest" => {
            let full = args.flag("--full");
            args.finish();
            std::process::exit(selftest(full));
        }

        "jobs" => {
            args.finish();
            println!("campaign_recheck jobs  (build {})", build_id());
            println!();
            for j in JOBS {
                println!("{}", j.name);
                println!("  {}", j.what);
                println!("  space      : {}", j.space());
                match j.published {
                    Some(p) => println!("  published  : {p}  (re-derived by the shipped relation in the same pass)"),
                    None => println!("  published  : -- (not a published cell)"),
                }
                println!("  why        : {}", j.why);
                println!();
            }
            println!("Not here, and why -- see README.md:");
            println!("  4- and 5-colour SAFE zeros : refuted outright by campaign_dual, which");
            println!("                               already models rigid motion.  A corrected");
            println!("                               PASS there would contradict an exhibited");
            println!("                               execution, so the zero is forced.");
            println!("  2-colour regular and safe  : forced by the two-colour impossibility");
            println!("                               certificate, which covers all 1 679 616.");
            println!("  3-colour safe              : Certified(safe) is contained in");
            println!("                               Certified(regular); re-verify the regular");
            println!("                               winners instead of sweeping 387 million.");
        }

        "job" => {
            let rest0 = args.rest.clone();
            let name = rest0.first().cloned().unwrap_or_default();
            let Some(job) = job_by_name(&name) else {
                eprintln!("unknown job \"{name}\".  `campaign_recheck jobs` lists them.");
                std::process::exit(2);
            };
            args.rest.remove(args.rest.iter().position(|x| *x == name).unwrap());
            let (shard, nshards) = args.opt("--shard").map_or((0, 1), |s| parse_shard(&s));
            let cfg = RunCfg {
                threads: args.num("--threads", default_threads()).max(1),
                chunk: args.num::<u64>("--chunk", 1 << 14).max(1),
                shard,
                nshards,
                out: args.opt("--out").unwrap_or_else(|| "out".to_string()),
                max_record: args.num("--max-record", 2_000_000usize),
                quiet: args.flag("--quiet"),
            };
            args.finish();
            eprintln!("== {} ==", job.describe());
            eprintln!("== build {} ==", build_id());
            let t0 = Instant::now();
            let p = run_job(job, &cfg);
            print_job_result(job, &p, t0.elapsed(), &cfg);
        }

        "probe" => {
            let samples: u64 = args.num("--samples", 10000);
            let only = args.rest.iter().find(|x| !x.starts_with('-')).cloned();
            if let Some(o) = &only {
                args.rest.remove(args.rest.iter().position(|x| x == o).unwrap());
            }
            args.finish();
            println!("campaign_recheck probe  (build {})", build_id());
            println!();
            for job in JOBS {
                if let Some(o) = &only {
                    if o != job.name {
                        continue;
                    }
                }
                let (ms, p) = probe(job, samples);
                print_probe(job, samples, ms, &p);
            }
            println!("Cost is NOT uniform across these spaces (600x across apart parts at three");
            println!("colours, 71x across contiguous five-colour shards).  Treat every projection");
            println!("as an order of magnitude and re-probe on the machine that will run it.");
        }

        "audit" => {
            let out = args.opt("--out").unwrap_or_else(|| "out".to_string());
            let nshards: u64 = args.num("--shards", 1);
            let only = args.opt("--job");
            let chunk: u64 = args.num("--chunk", 1 << 14);
            args.finish();
            let mut bad = 0;
            // "no checkpoint" must not look like "complete".  An audit that
            // finds nothing and exits 0 is the silence this whole directory is
            // built to avoid.
            let mut seen_any = false;
            for job in JOBS {
                if let Some(o) = &only {
                    if o != job.name {
                        continue;
                    }
                }
                let mut tot = Partial::default();
                let mut have = 0u64;
                let mut missing = Vec::new();
                for s in 0..nshards {
                    let fp = fingerprint(job, (s, nshards), chunk);
                    let path = format!("{out}/state-{}-{}.txt", job.name, s);
                    if !std::path::Path::new(&path).exists() {
                        continue;
                    }
                    let (lo, hi) = shard_range(job.space(), s, nshards);
                    match read_state(&path, &fp) {
                        Some((wm, p)) => {
                            have += 1;
                            tot.merge(&p);
                            if wm < hi {
                                missing.push(format!("shard {s}: watermark {wm} < {hi}"));
                            }
                            let _ = lo;
                        }
                        None => missing.push(format!("shard {s}: unreadable")),
                    }
                }
                if have == 0 {
                    continue;
                }
                seen_any = true;
                println!("{} -- {}", job.name, job.describe());
                println!("  shards with a checkpoint : {have}/{nshards}");
                println!("  candidates scanned       : {} of {}", tot.scanned, job.space());
                println!("  considered/fsync/ssync   : {} / {} / {}", tot.considered, tot.fsync, tot.ssync);
                println!("  yes shipped / corrected  : {} / {}", tot.yes_shipped, tot.yes_corrected);
                println!("  lost / gained            : {} / {}", tot.only_shipped, tot.only_corrected);
                let complete = have == nshards && missing.is_empty() && tot.scanned == job.space();
                if complete {
                    println!("  COMPLETE");
                    if let Some(p) = job.published {
                        println!(
                            "  published {p}: {}",
                            if tot.yes_shipped == p { "REPRODUCED" } else { "*** NOT REPRODUCED ***" }
                        );
                        if tot.yes_shipped != p {
                            bad += 1;
                        }
                    }
                } else {
                    println!("  INCOMPLETE -- these numbers are not a result:");
                    for m in missing.iter().take(10) {
                        println!("    {m}");
                    }
                    if have != nshards {
                        println!("    {} shard checkpoints are absent", nshards - have);
                    }
                    bad += 1;
                }
                println!();
            }
            if !seen_any {
                match &only {
                    Some(o) => println!("no checkpoint for job \"{o}\" in {out}/ -- nothing has been run."),
                    None => println!("no checkpoints in {out}/ -- nothing has been run."),
                }
                println!("This is NOT a complete campaign.  `run.sh run <job>` writes them.");
                std::process::exit(1);
            }
            std::process::exit(if bad > 0 { 1 } else { 0 });
        }

        "list" => {
            let n: u32 = args.num("-n", 3);
            let class_l = args.flag("-L");
            let light = args
                .opt("--light")
                .map_or(Light::Regular, |s| Light::parse(&s).unwrap_or_else(|| usage()));
            let rel = args
                .opt("--relation")
                .map_or(Rel::Corrected, |s| Rel::parse(&s).unwrap_or_else(|| usage()));
            args.finish();
            let mut ck = Checker::new(n, light, rel);
            let stdin = std::io::stdin();
            let out = std::io::stdout();
            let mut w = std::io::BufWriter::new(out.lock());
            for line in stdin.lock().lines() {
                let line = line.unwrap_or_default();
                let code = line.trim();
                if code.is_empty() || code.starts_with('#') {
                    continue;
                }
                match Algo::parse(n, class_l, code) {
                    Ok(a) => {
                        let _ = writeln!(w, "{} {}", if ck.check(&a) { "PASS" } else { "fail" }, a.code());
                    }
                    Err(e) => {
                        eprintln!("skipping \"{code}\": {e}");
                    }
                }
            }
        }

        "draw" => {
            let n: u32 = args.num("-n", 3);
            let class_l = args.flag("-L");
            let k: u64 = args.num("--algorithms", 1000);
            let seed: u64 = args.num("--seed", 1);
            let apart_from = args.opt("--apart-from");
            args.finish();
            let nrules = Algo::nrules(n, class_l);
            let base = (n * n) as usize;
            let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            let mut digits = vec![0u32; nrules];
            // apart halves read from a file, if given: the hard population is
            // built by crossing known-hard apart parts with random co-located
            // parts, which is the only way to reach a YES rate worth measuring
            let parts: Vec<Algo> = match &apart_from {
                None => Vec::new(),
                Some(p) => {
                    let text = fs::read_to_string(p).unwrap_or_else(|e| {
                        eprintln!("cannot read {p}: {e}");
                        std::process::exit(2);
                    });
                    text.lines()
                        .map(|l| l.trim())
                        .filter(|l| !l.is_empty() && !l.starts_with('#'))
                        .filter_map(|l| Algo::parse(n, class_l, l).ok())
                        .collect()
                }
            };
            if apart_from.is_some() && parts.is_empty() {
                eprintln!("--apart-from gave no parseable algorithm of this model");
                std::process::exit(2);
            }
            let out = std::io::stdout();
            let mut w = std::io::BufWriter::new(out.lock());
            for i in 0..k {
                for d in digits.iter_mut() {
                    *d = (xorshift(&mut rng) % (3 * n) as u64) as u32;
                }
                let mut a = Algo::from_digits(n, class_l, &digits);
                if !parts.is_empty() && !class_l {
                    let src = parts[(i as usize) % parts.len()];
                    for j in 0..base {
                        a.nc[base + j] = src.nc[base + j];
                        a.mv[base + j] = src.mv[base + j];
                    }
                }
                let _ = writeln!(w, "{}", a.code());
            }
        }

        "differential" => {
            let n: u32 = args.num("-n", 3);
            let class_l = args.flag("-L");
            let light = args
                .opt("--light")
                .map_or(Light::Regular, |s| Light::parse(&s).unwrap_or_else(|| usage()));
            let rel = args
                .opt("--relation")
                .map_or(Rel::Corrected, |s| Rel::parse(&s).unwrap_or_else(|| usage()));
            let k: u64 = args.num("--algorithms", 2000);
            let walks: usize = args.num("--walks", 10);
            let events: usize = args.num("--events", 120);
            let seed: u64 = args.num("--seed", 1);
            args.finish();
            let mut rep = None;
            let st = differential(n, class_l, light, rel, k, walks, events, seed, &mut rep);
            if let Some(r) = rep {
                println!("{r}");
            }
            println!("relation under test    : {}", rel.name());
            println!("algorithms drawn       : {}", st.algorithms);
            println!("exact executions       : {}", st.walks);
            println!("exact events replayed  : {}", st.events);
            println!("  reached rendezvous   : {}", st.gathered);
            println!("  truncated (overflow) : {}", st.truncated);
            println!("  no abstract initial  : {}", st.no_init);
            let c = st.cov;
            println!("coverage -- Looks with the other robot in flight     : {}", c.look_inflight);
            println!("  seen AT the looker's position while apart          : {}", c.look_colocated_while_apart);
            println!("  seen AWAY from it while together                   : {}", c.look_apart_rule_while_same);
            println!("coverage -- completing moves                        : {}", c.end_moves);
            println!(
                "  in the four undecidable END_MOVE cells            : {} / {} / {} / {}",
                c.em_branch[0], c.em_branch[1], c.em_branch[2], c.em_branch[3]
            );
            println!("  that separated two robots standing together      : {}", c.em_left_same);
            println!("  that joined them                                 : {}", c.em_reached_same);
            println!("max successors seen    : {} (bound {})", st.max_succ, MAXSUCC);
            println!("max compatible set     : {}", st.max_set);
            println!("UNMATCHED TRANSITIONS  : {}", st.unmatched);
            println!("FALSE TERMINALS        : {}", st.false_terminal);
            let clean = st.unmatched == 0 && st.false_terminal == 0 && st.no_init == 0;
            println!(
                "verdict                : {}",
                match (rel, clean) {
                    (Rel::Corrected, true) => "the abstraction simulated every exact transition replayed",
                    (Rel::Corrected, false) => "SIMULATION BROKEN -- PASS IS NOT A PROOF",
                    (Rel::Shipped, false) => "negative control: the shipped relation was caught, as it must be",
                    (Rel::Shipped, true) => "NEGATIVE CONTROL FAILED -- this differential cannot see the known defect",
                }
            );
        }

        "verify" => {
            let n: u32 = args.num("-n", 3);
            let class_l = args.flag("-L");
            let light = args
                .opt("--light")
                .map_or(Light::Regular, |s| Light::parse(&s).unwrap_or_else(|| usage()));
            let rest = args.finish();
            let Some(code) = rest.first() else { usage() };
            let a = Algo::parse(n, class_l, code).unwrap_or_else(|e| {
                eprintln!("{e}");
                std::process::exit(2);
            });
            let v = |b: bool| if b { "PASS" } else { "fail" };
            println!("algorithm  : {}", a.code());
            println!("FSYNC      : {}", v(check_fsync(&a)));
            println!("SSYNC      : {}", v(check_ssync(&a)));
            for rel in [Rel::Shipped, Rel::Corrected] {
                let mut ck = Checker::new(n, light, rel);
                println!(
                    "ASYNC {:<7} {:<9} : {}",
                    light.name(),
                    rel.name(),
                    v(ck.check(&a))
                );
            }
            println!(
                "co-located rules differ from apart rules : {}",
                if a.distance_aware_in_effect() { "yes" } else { "no (the defect's precondition is absent)" }
            );
        }

        _ => usage(),
    }
}
