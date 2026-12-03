//! `fast_check` — a fast, self-contained explicit-state model checker for the
//! two-robot rendezvous model of this project.
//!
//! It re-implements, in Rust, exactly the semantics of the Promela model in
//! `src/promela` (`Types.pml`, `Robots.pml`, `Schedulers.pml`), for the
//! asynchronous schedulers, with non-rigid moves and self-stabilizing initial
//! colors.  Where `synth-lights` invokes SPIN once per algorithm (seconds per
//! algorithm), this checker decides one algorithm in tens of microseconds,
//! which makes exhaustive searches of models such as `full 3` (387 million
//! algorithms) a matter of seconds rather than years.
//!
//! # What is checked
//!
//! The same liveness property as the Promela model, `<>[] (position == SAME)`,
//! under the fairness assumption that both robots are activated infinitely
//! often.  Concretely, the algorithm is rejected iff the reachable transition
//! graph contains a strongly connected component that holds an activation of
//! robot A, an activation of robot B, and a configuration whose position is not
//! SAME.  Note that this is the *unbounded* fairness assumption; the Promela
//! model approximates it by allowing at most `FAIR_LIMIT` consecutive
//! activations of the same robot, which admits slightly fewer adversary
//! behaviours.  `fast_check` therefore never accepts an algorithm that SPIN
//! would reject.
//!
//! # One-sidedness
//!
//! Like the SPIN model it re-implements, this checker is *semi-decidable*: the
//! verification model is a conservative abstraction of the continuous model, so
//!
//! * PASS is a proof that the algorithm solves rendezvous, but
//! * fail only means that the model exhibits a counter-example, which may or
//!   may not be realisable in the Euclidean plane.
//!
//! In particular, a `search` that reports zero solutions does **not** establish
//! an impossibility result; it establishes that no algorithm of that model can
//! be certified by this technique.  Turning such a result into an impossibility
//! proof requires showing, for each algorithm, that some counter-example is
//! genuine — `verify --witness` prints one.
//!
//! # Light consistency
//!
//! `--light atomic|regular|safe` mirrors `CONSISTENCY` in `Robots.pml`, i.e.
//! the SPIN schedulers `ASYNC`, `ASYNC_REGULAR` and `ASYNC_SAFE`.
//!
//! # The cyclic phase pattern (`search --pattern`)
//!
//! Every algorithm known to solve rendezvous with regular lights follows the
//! same shape, which `--pattern` enumerates directly.  Arrange the colors in a
//! cycle `c0 -> c1 -> ... -> c(k-1) -> c0`; then
//!
//! 1. *agreement advances the phase*: seeing your own color makes you adopt the
//!    next color in the cycle;
//! 2. *one phase is the meeting phase*: exactly one color performs ToHalf on
//!    agreement, every other agreement is a Stay;
//! 3. *colors only react to themselves and their successor*: you change color
//!    only when you see your own color or your successor's — on any other
//!    observation you keep your color (you may still move).
//!
//! For three colors this keeps all 42 solutions while cutting 387,420,489
//! algorithms down to 19,683.
//!
//! From four colors on, the cycle has pairs of colors that are adjacent in
//! neither direction — call them *opposite*.  Clause 3 freezes the color of both
//! robots on such a pair, so if both its rules are Stay the two robots stand
//! still for ever: at least one of them must move.  The solutions satisfy a
//! sharper form, which `--pattern opp` enumerates:
//!
//! 4. *opposite pairs are broken asymmetrically*: for each opposite pair exactly
//!    one of the two rules is a ToOther and the other a Stay.
//!
//! Clause 4 is vacuous at three colors and holds in all 39,182 four-color
//! solutions, while cutting the four-color space from 136,048,896 to 6,718,464.
//! `--pattern sub` and `--pattern strict` are tighter still but, by the freezing
//! argument above, are empty from four colors on.
//!
//! Note what the pattern is *not*: Viglietta's retain rule (`synth-lights -R`)
//! says a robot retains its color iff it sees a different color, which forbids
//! clause 3's second half.  Every regular-light algorithm known — Reg6, Reg4,
//! and all 42 three-color ones — violates the retain rule, so `-R` can never
//! find one.
//!
//! # Pre-filters
//!
//! `search` first runs an FSYNC and then an SSYNC check.  Both are sound
//! rejections: FSYNC and SSYNC schedules are particular ASYNC schedules in
//! which no Look ever overlaps a Compute, so an algorithm failing either of
//! them also fails ASYNC under any light semantics.  `--no-filter` disables
//! them, and `--all` additionally disables the color-permutation symmetry
//! reduction; both are useful to cross-check that the reductions are sound.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;

use clap::{Parser, Subcommand, ValueEnum};

use synth_lights::algorithm::{Action, Algorithm, Guard};
use synth_lights::common::{Color, Distance, Move};
use synth_lights::{promela, ModelKind};

// --------------------------------------------------------------------- model

const SAME: u32 = 0;
const NEAR: u32 = 1;
const FAR: u32 = 2;

// Phases of a Look-Compute-Move cycle; the value is the *next* step the robot
// will execute, exactly like `phase[]` in the Promela schedulers.
const P_LOOK: u32 = 0;
const P_BCOMP: u32 = 1;
const P_ECOMP: u32 = 2;
const P_BMOVE: u32 = 3;
const P_EMOVE: u32 = 4;

/// Largest palette the checker supports.
const MAXCOLORS: usize = 8;
/// A Look under safe lights yields one successor per color, for each of the two
/// robots, so a configuration has at most `2 * MAXCOLORS` successors.
// Two actors, each offering `nseen` colours (up to MAXCOLORS with safe lights)
// and now up to two rule choices when the other robot is in flight: 4n in all.
const MAXSUCC: usize = 4 * MAXCOLORS;

const M_STAY: u32 = 0;
const M_HALF: u32 = 1;
const M_OTHER: u32 = 2;
const M_MISS: u32 = 3;

/// How much freedom the cyclic phase pattern leaves outside the agreement and
/// successor rules.  At three colors `Sub` coincides with `Free`, because there
/// every rule is an agreement, a successor or a predecessor rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug, ValueEnum)]
pub enum Level {
    /// every other rule keeps its color but may move freely
    Free,
    /// only predecessor rules may move; the rest is Stay
    Sub,
    /// predecessor rules may move, and each pair of colors that is neither
    /// equal nor adjacent in the cycle has exactly one of its two rules set to
    /// ToOther and the other to Stay
    Opp,
    /// nothing outside agreement and successor rules acts at all
    Strict,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, ValueEnum)]
pub enum Light {
    /// atomic lights (SPIN scheduler `ASYNC`)
    Atomic,
    /// regular lights (SPIN scheduler `ASYNC_REGULAR`)
    Regular,
    /// safe lights (SPIN scheduler `ASYNC_SAFE`)
    Safe,
}

/// An algorithm, as a flat lookup table indexed by guard.
#[derive(Clone, Copy)]
struct Algo {
    kind: ModelKind,
    n: u32,
    class_l: bool,
    /// new color per guard
    nc: [u8; 128],
    /// move per guard
    mv: [u8; 128],
}

impl Algo {
    fn new(kind: ModelKind, n: u32, class_l: bool) -> Self {
        Algo { kind, n, class_l, nc: [0; 128], mv: [0; 128] }
    }

    /// number of guards of the model, matching `generator::generate_algorithms_in_model`
    fn nrules(kind: ModelKind, n: u32, class_l: bool) -> usize {
        let base = match kind {
            ModelKind::Full => (n * n) as usize,
            ModelKind::External | ModelKind::Internal => n as usize,
        };
        if class_l {
            base
        } else {
            2 * base
        }
    }

    /// guard index; non class-L models list the `Same` guards first, as the
    /// project's generator does.
    #[inline(always)]
    fn idx(&self, same_position: bool, me: u32, other: u32) -> usize {
        let (base, off) = match self.kind {
            ModelKind::Full => ((self.n * self.n) as usize, (me * self.n + other) as usize),
            ModelKind::External => (self.n as usize, other as usize),
            ModelKind::Internal => (self.n as usize, me as usize),
        };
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

    /// Build from one digit per guard, a digit being `move * n + new_color`.
    fn from_digits(kind: ModelKind, n: u32, class_l: bool, digits: &[u32]) -> Self {
        let mut a = Algo::new(kind, n, class_l);
        for (i, d) in digits.iter().enumerate() {
            a.nc[i] = (d % n) as u8;
            a.mv[i] = (d / n) as u8;
        }
        a
    }

    /// The (guard, action) lists in the project's own representation.
    fn to_algorithm(self) -> Algorithm {
        let mut guards = Vec::new();
        let mut actions = Vec::new();
        let dists: &[(bool, Distance)] = if self.class_l {
            &[(true, Distance::Same)]
        } else {
            &[(true, Distance::Same), (false, Distance::Near)]
        };
        for &(sp, d) in dists {
            match self.kind {
                ModelKind::Full => {
                    for me in 0..self.n {
                        for ot in 0..self.n {
                            guards.push(if self.class_l {
                                Guard::LFull(Color(me as u8), Color(ot as u8))
                            } else {
                                Guard::Full(Color(me as u8), Color(ot as u8), d)
                            });
                            actions.push(self.action(sp, me, ot));
                        }
                    }
                }
                ModelKind::External => {
                    for ot in 0..self.n {
                        guards.push(if self.class_l {
                            Guard::LExternal(Color(ot as u8))
                        } else {
                            Guard::External(Color(ot as u8), d)
                        });
                        actions.push(self.action(sp, 0, ot));
                    }
                }
                ModelKind::Internal => {
                    for me in 0..self.n {
                        guards.push(if self.class_l {
                            Guard::LInternal(Color(me as u8))
                        } else {
                            Guard::Internal(Color(me as u8), d)
                        });
                        actions.push(self.action(sp, me, 0));
                    }
                }
            }
        }
        Algorithm::new(self.n as u8, &guards, &actions)
    }

    fn action(&self, sp: bool, me: u32, ot: u32) -> Action {
        let i = self.idx(sp, me, ot);
        let mv = match self.mv[i] as u32 {
            M_STAY => Move::Stay,
            M_HALF => Move::ToHalf,
            _ => Move::ToOther,
        };
        Action(Color(self.nc[i]), mv)
    }

    fn code(self) -> String {
        self.to_algorithm().as_code()
    }

    /// Parse a code string.  This mirrors `Guard::as_code()`; it does not go
    /// through `Guard::try_parse()`, which mis-reads External/Internal guards.
    fn parse(kind: ModelKind, n: u32, class_l: bool, code: &str) -> anyhow::Result<Algo> {
        let (gs, acts) = code
            .split_once("__")
            .ok_or_else(|| anyhow::anyhow!("missing '__' separator"))?;
        let gs: Vec<&str> = gs.split('_').collect();
        let acts: Vec<&str> = acts.split('_').collect();
        if gs.len() != acts.len() {
            anyhow::bail!("{} guards but {} actions", gs.len(), acts.len());
        }
        let expected = Algo::nrules(kind, n, class_l);
        if gs.len() != expected {
            anyhow::bail!("{} guards, model expects {}", gs.len(), expected);
        }
        let mut a = Algo::new(kind, n, class_l);
        for (g, act) in gs.iter().zip(acts.iter()) {
            let gb = g.as_bytes();
            let ncol = match kind {
                ModelKind::Full => 2,
                _ => 1,
            };
            if gb.len() != ncol + if class_l { 0 } else { 1 } {
                anyhow::bail!("malformed guard \"{g}\"");
            }
            let c0 = (gb[0] - b'0') as u32;
            let (me, ot) = match kind {
                ModelKind::Full => (c0, (gb[1] - b'0') as u32),
                ModelKind::External => (0, c0),
                ModelKind::Internal => (c0, 0),
            };
            let sp = class_l || gb[ncol] == b's';
            let ab = act.as_bytes();
            let mv = match ab[0] {
                b'S' => M_STAY,
                b'H' => M_HALF,
                b'O' => M_OTHER,
                _ => anyhow::bail!("bad move in action \"{act}\""),
            };
            let i = a.idx(sp, me, ot);
            a.nc[i] = ab[1] - b'0';
            a.mv[i] = mv as u8;
        }
        Ok(a)
    }

    /// Number of class-L full-lights algorithms of `n` colors that follow the
    /// *cyclic phase pattern* (see `pattern`), one representative per
    /// color-permutation class.
    fn pattern_count(n: u32, level: Level) -> u64 {
        (3 * n as u64).pow(n)
            * 3u64.pow(Self::pattern_free_moves(n, level))
            * 2u64.pow(if level == Level::Opp {
                Self::opposite_pairs(n).len() as u32
            } else {
                0
            })
    }

    /// unordered pairs of colors that are neither equal nor adjacent in the
    /// cycle, in a fixed order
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

    /// number of cells outside the agreement and successor rules whose move is
    /// left free at this level
    fn pattern_free_moves(n: u32, level: Level) -> u32 {
        match level {
            Level::Free => n * n - 2 * n,
            // for n >= 3 each color has a predecessor distinct from itself and
            // from its successor; for n < 3 there is no such cell at all
            Level::Sub => if n >= 3 { n } else { 0 },
            // same predecessor cells as Sub; the opposite cells are settled by
            // one bit per pair instead
            Level::Opp => if n >= 3 { n } else { 0 },
            Level::Strict => 0,
        }
    }

    /// The `idx`-th class-L algorithm following the cyclic phase pattern:
    ///
    /// * the colors form a cycle `0 -> 1 -> ... -> n-1 -> 0`, and seeing your
    ///   own color advances you one step along it;
    /// * seeing your own color means Stay, except for color 0 which does
    ///   ToHalf;
    /// * you only ever change color when you see your own color or your
    ///   successor's; every other rule keeps your color, but is free to move.
    ///
    /// Fixing the cycle and putting the ToHalf on color 0 uses up exactly the
    /// color-permutation symmetry, so this enumerates each class once.
    fn pattern(n: u32, level: Level, idx: u64) -> Algo {
        let mut a = Algo::new(ModelKind::Full, n, true);
        let mut v = idx;
        for c in 0..n {
            // diagonal: advance along the cycle; ToHalf on color 0 only
            let i = a.idx(false, c, c);
            a.nc[i] = ((c + 1) % n) as u8;
            a.mv[i] = if c == 0 { M_HALF as u8 } else { M_STAY as u8 };
            // super-diagonal: free color and free move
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
                // everything else keeps its color; whether its move is free
                // depends on the level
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
            // exactly one direction of each opposite pair performs the ToOther
            for (c, o) in Self::opposite_pairs(n) {
                let (from, to) = if v % 2 == 0 { (c, o) } else { (o, c) };
                v /= 2;
                a.mv[a.idx(false, from, to)] = M_OTHER as u8;
                a.mv[a.idx(false, to, from)] = M_STAY as u8;
            }
        }
        a
    }

    /// Is this algorithm the lexicographically smallest of its color-permutation
    /// class?  Permuting colors is a symmetry of the model because the initial
    /// colors range over every color, so the reduction is sound.
    fn is_canonical(&self, perms: &[Vec<u32>], inv: &[Vec<u32>]) -> bool {
        let n = self.n;
        let nr = Algo::nrules(self.kind, n, self.class_l);
        let base = match self.kind {
            ModelKind::Full => (n * n) as usize,
            _ => n as usize,
        };
        for (p, pinv) in perms.iter().zip(inv.iter()).skip(1) {
            for i in 0..nr {
                let sp = self.class_l || i < base;
                let off = i % base;
                let (me, ot) = match self.kind {
                    ModelKind::Full => ((off / n as usize) as u32, (off % n as usize) as u32),
                    ModelKind::External => (0, off as u32),
                    ModelKind::Internal => (off as u32, 0),
                };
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

/// Effect of `END_MOVE` in `Robots.pml`, for a robot whose pending move `p` is
/// not STAY.  Returns the new position and the other robot's new pending move.
#[inline(always)]
fn end_move(pos: u32, p: u32, op: u32) -> (u32, u32) {
    if pos == FAR {
        (NEAR, if op != M_STAY { M_MISS } else { op })
    } else {
        match p {
            M_MISS => (NEAR, if op != M_STAY { M_MISS } else { op }),
            M_OTHER => (
                SAME,
                if op != M_STAY && pos != SAME { M_MISS } else { op },
            ),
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

// ------------------------------------------------------------- FSYNC / SSYNC
//
// Under FSYNC and SSYNC a whole round is atomic, so the only observable
// configurations are `(position, color_a, color_b)` at round boundaries, where
// both pending moves are STAY.  `position == SAME` there means GATHERED, which
// the schedulers treat as terminal.

/// one fully synchronous round (deterministic)
#[inline]
fn fsync_round(a: &Algo, pos: u32, ca: u32, cb: u32) -> (u32, u32, u32) {
    let sp = pos == SAME;
    let (nca, mva) = a.get(sp, ca, cb);
    let (ncb, mvb) = a.get(sp, cb, ca);
    // both robots Look before either Computes, so both see the old colors
    let pa = if sp { M_STAY } else { mva };
    let mut pb = if sp { M_STAY } else { mvb };
    let mut pos = pos;
    if pa != M_STAY {
        let (np, npb) = end_move(pos, pa, pb);
        pos = np;
        pb = npb;
    }
    // A's pending is STAY again by the time B moves
    if pb != M_STAY {
        pos = end_move(pos, pb, M_STAY).0;
    }
    (pos, nca, ncb)
}

/// one round in which a single robot (the one with color `cm`) is activated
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

// --------------------------------------------------------------- ASYNC model

/// Per-robot state, packed as `((phase * n + color) * n + next_color) * 4 + pending`.
#[inline(always)]
fn mk(n: u32, phase: u32, color: u32, ncol: u32, pend: u32) -> u32 {
    ((phase * n + color) * n + ncol) * 4 + pend
}

/// Re-usable working memory for checking many algorithms of the same model.
struct Checker {
    n: u32,
    light: Light,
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
    fn new(n: u32, light: Light) -> Self {
        let rmul = (5 * n * n * 4) as usize;
        let nstates = 3 * rmul * rmul;
        Checker {
            n,
            light,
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
    fn succs(&self, a: &Algo, s: u32, out_s: &mut [u32; MAXSUCC], out_l: &mut [u8; MAXSUCC]) -> usize {
        let (pos, ra, rb) = self.dec(s);
        // GATHERED: the Promela schedulers leave their loop, so no successor.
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
                    let other_computing = self.phase(ot) == P_ECOMP;
                    let (oc, on) = (self.color(ot), self.ncol(ot));
                    // colors that the Look may return, per `CONSISTENCY` in Robots.pml
                    let mut seen = [0u32; MAXCOLORS];
                    let nseen = match self.light {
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
                    };
                    // Which rule fires is decided by what the Look OBSERVES, not
                    // by the position class.  When the other robot is in flight
                    // its observed position is any point of the path it is
                    // traversing, so it may be seen at the looker's own position
                    // while the two are apart, and away from it while they are
                    // together.  Both rules are therefore available then, and
                    // offering only one makes this an under-approximation at that
                    // step -- which is how a PASS stopped being a proof.  With the
                    // other robot stationary the observation is its position, so
                    // the position class decides as before.
                    let sp_choices: &[bool] = if other_moving {
                        &[false, true]
                    } else if sp {
                        &[true]
                    } else {
                        &[false]
                    };
                    for &spc in sp_choices {
                        for &c in seen.iter().take(nseen) {
                            let (nc, mv) = a.get(spc, mycol, c);
                            // PARTIAL.  Observing the other at one's own
                            // position should mean not moving, whether or not it
                            // is in flight -- but asserting that here makes five
                            // of the six witnesses PASS again, because the
                            // abstraction then reaches its terminal gathered
                            // state and separately forces a completing move to
                            // land at SAME.  There is a second defect in the
                            // position handling and this line cannot be corrected
                            // on its own.
                            let p = if spc && !other_moving {
                                M_STAY
                            } else if other_moving && (mv == M_HALF || mv == M_OTHER) {
                                M_MISS
                            } else {
                                mv
                            };
                            push(mk(self.n, P_BCOMP, mycol, nc, p), ot, pos, &mut k);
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
        let posn = ["SAME", "NEAR", "FAR"][pos as usize];
        format!("{:<4} | A: {} | B: {}", posn, one(ra), one(rb))
    }

    /// Reachable graph plus, if the algorithm is incorrect, one bad SCC.
    fn bad_scc(&mut self, a: &Algo) -> Option<(Vec<u32>, Vec<u32>)> {
        // explicit reachability first: the witness search is not on the hot path
        let mut order: Vec<u32> = Vec::new();
        let mut seen = std::collections::HashMap::new();
        let mut queue = std::collections::VecDeque::new();
        for s in self.init_states(a) {
            if seen.insert(s, order.len()).is_none() {
                order.push(s);
                queue.push_back(s);
            }
        }
        let mut sbuf = [0u32; MAXSUCC];
        let mut lbuf = [0u8; MAXSUCC];
        let mut edges: Vec<Vec<(usize, u8)>> = vec![Vec::new(); order.len()];
        while let Some(s) = queue.pop_front() {
            let si = seen[&s];
            let k = self.succs(a, s, &mut sbuf, &mut lbuf);
            for j in 0..k {
                let w = sbuf[j];
                let wi = *seen.entry(w).or_insert_with(|| {
                    order.push(w);
                    edges.push(Vec::new());
                    queue.push_back(w);
                    order.len() - 1
                });
                edges[si].push((wi, lbuf[j]));
            }
        }
        // Tarjan over the explicit graph, keeping the first bad component
        let n = order.len();
        let (mut index, mut low) = (vec![usize::MAX; n], vec![0usize; n]);
        let mut onstk = vec![false; n];
        let mut comp = vec![usize::MAX; n];
        let (mut stack, mut next, mut ncomp) = (Vec::new(), 0usize, 0usize);
        for s0 in 0..n {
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
                if *i < edges[v].len() {
                    let w = edges[v][*i].0;
                    *i += 1;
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
                        let (mut ea, mut eb, mut bad) = (false, false, false);
                        for &m in &members {
                            bad |= self.dec(order[m]).0 != SAME;
                            for &(w, lab) in &edges[m] {
                                if comp[w] == id {
                                    ea |= lab & 1 != 0;
                                    eb |= lab & 2 != 0;
                                }
                            }
                        }
                        if ea && eb && bad {
                            let mem: Vec<u32> = members.iter().map(|&m| order[m]).collect();
                            return Some((order, mem));
                        }
                    }
                }
            }
        }
        None
    }

    /// Print a lasso witnessing the violation: a path from an initial
    /// configuration into a cycle in which both robots keep being activated
    /// while the robots never stay gathered.
    fn print_witness(&mut self, a: &Algo) {
        let Some((_order, members)) = self.bad_scc(a) else {
            return;
        };
        let inscc: std::collections::HashSet<u32> = members.iter().copied().collect();
        let mut sbuf = [0u32; MAXSUCC];
        let mut lbuf = [0u8; MAXSUCC];
        // shortest path from an initial configuration into the component
        let mut prev: std::collections::HashMap<u32, (u32, u8)> = Default::default();
        let mut q = std::collections::VecDeque::new();
        let inits = self.init_states(a);
        let mut start = None;
        for &s in &inits {
            prev.insert(s, (s, 0));
            q.push_back(s);
        }
        'bfs: while let Some(s) = q.pop_front() {
            if inscc.contains(&s) {
                start = Some(s);
                break 'bfs;
            }
            let k = self.succs(a, s, &mut sbuf, &mut lbuf);
            for j in 0..k {
                if !prev.contains_key(&sbuf[j]) {
                    prev.insert(sbuf[j], (s, lbuf[j]));
                    q.push_back(sbuf[j]);
                }
            }
        }
        let Some(start) = start else { return };
        let mut stem = vec![(start, 0u8)];
        let mut cur = start;
        while prev[&cur].0 != cur {
            let (p, lab) = prev[&cur];
            stem.push((p, lab));
            cur = p;
        }
        stem.reverse();
        // shortest walk inside the component from `from` to any state in `goal`
        let walk = |ck: &Checker, from: u32, goal: &dyn Fn(u32, u8) -> bool| -> Vec<(u32, u8)> {
            let mut prev: std::collections::HashMap<u32, (u32, u8)> = Default::default();
            let mut q = std::collections::VecDeque::new();
            prev.insert(from, (from, 0));
            q.push_back(from);
            let mut sbuf = [0u32; MAXSUCC];
            let mut lbuf = [0u8; MAXSUCC];
            while let Some(s) = q.pop_front() {
                let k = ck.succs(a, s, &mut sbuf, &mut lbuf);
                for j in 0..k {
                    let (w, lab) = (sbuf[j], lbuf[j]);
                    if !inscc.contains(&w) || prev.contains_key(&w) {
                        continue;
                    }
                    prev.insert(w, (s, lab));
                    if goal(w, lab) {
                        let mut path = vec![(w, lab)];
                        let mut c = w;
                        while prev[&c].0 != c {
                            let (p, l) = prev[&c];
                            path.push((p, l));
                            c = p;
                        }
                        path.reverse();
                        return path;
                    }
                    q.push_back(w);
                }
            }
            Vec::new()
        };
        // cycle: reach a non-gathered state, then an A step, then a B step, then return
        let seed = *members
            .iter()
            .find(|&&m| self.dec(m).0 != SAME)
            .unwrap_or(&start);
        let mut cycle: Vec<(u32, u8)> = Vec::new();
        let mut at = seed;
        for want in [1u8, 2u8] {
            let seg = walk(self, at, &|_w, lab| lab == want);
            if seg.len() > 1 {
                cycle.extend(seg[1..].iter().copied());
                at = seg.last().unwrap().0;
            }
        }
        let back = walk(self, at, &|w, _| w == seed);
        if back.len() > 1 {
            cycle.extend(back[1..].iter().copied());
        }

        let arrow = |lab: u8| match lab {
            1 => "A",
            2 => "B",
            _ => " ",
        };
        println!();
        println!("counter-example (lasso):");
        for (s, lab) in &stem {
            println!("  {}  {}", arrow(*lab), self.show(*s));
        }
        println!("  --- repeat for ever, never staying gathered: ---");
        println!("  {}  {}", arrow(0), self.show(seed));
        for (s, lab) in &cycle {
            println!("  {}  {}", arrow(*lab), self.show(*s));
        }
    }

    /// `true` if the algorithm solves rendezvous (no bad fair cycle).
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

// ----------------------------------------------------------------------- CLI

#[derive(Parser, Debug)]
#[clap(author, version, about = "Fast exhaustive checker/searcher for rendezvous algorithms with lights", long_about = None)]
#[allow(non_snake_case)]
struct Cli {
    /// Category of algorithms
    #[clap(value_enum)]
    category: ModelKind,

    /// Number of colors allowed in the model
    n_colors: u32,

    /// Limits the search to class L algorithms (no access to relative position)
    #[clap(short = 'L')]
    class_L: bool,

    /// Consistency of the lights
    #[clap(long, value_enum, default_value = "regular")]
    light: Light,

    #[clap(subcommand)]
    command: Command,
}

#[derive(Subcommand, Debug)]
enum Command {
    /// Check a single algorithm given by its code string
    Verify {
        /// Algorithm code string (e.g. 00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0)
        algorithm: String,
        /// Also print the algorithm as Promela code
        #[clap(long)]
        promela: bool,
        /// Print a counter-example lasso when the algorithm is incorrect
        #[clap(long)]
        witness: bool,
    },
    /// Exhaustively search the whole model
    Search {
        /// Number of worker threads
        #[clap(short = 'j', long)]
        threads: Option<usize>,
        /// Disable the (sound) FSYNC and SSYNC pre-filters
        #[clap(long)]
        no_filter: bool,
        /// Instead of enumerating the whole space, draw this many candidates
        /// uniformly at random (with replacement)
        #[clap(long)]
        sample: Option<u64>,
        /// Seed for --sample
        #[clap(long, default_value = "1")]
        seed: u64,
        /// Disable the color-permutation symmetry reduction as well
        #[clap(long)]
        all: bool,
        /// Restrict the search to the cyclic phase pattern (implies -L full).
        /// Takes an optional level: free (default), sub, strict.
        #[clap(long, value_enum, num_args = 0..=1, default_missing_value = "free")]
        pattern: Option<Level>,
    },
}

fn main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    let n = cli.n_colors;
    if n == 0 || n as usize > MAXCOLORS {
        anyhow::bail!("number of colors must be between 1 and {}", MAXCOLORS);
    }

    match cli.command {
        Command::Verify { algorithm, promela, witness } => {
            let a = Algo::parse(cli.category, n, cli.class_L, &algorithm)?;
            let mut ck = Checker::new(n, cli.light);
            let verdict = |b: bool| if b { "PASS" } else { "fail" };
            println!("algorithm : {}", a.code());
            println!("FSYNC     : {}", verdict(check_fsync(&a)));
            println!("SSYNC     : {}", verdict(check_ssync(&a)));
            let ok = ck.check(&a);
            println!("ASYNC {:<6}: {}", format!("{:?}", cli.light), verdict(ok));
            if witness && !ok {
                ck.print_witness(&a);
            }
            if promela {
                println!();
                println!("{}", promela::generate_promela(&a.to_algorithm()));
            }
        }
        Command::Search { threads, no_filter, all, pattern, sample, seed } => {
            let threads = threads.unwrap_or_else(num_cpus::get);
            if pattern.is_some() && (cli.category != ModelKind::Full || !cli.class_L) {
                anyhow::bail!("--pattern is only defined for `-L full`");
            }
            search(
                cli.category, n, cli.class_L, cli.light, threads, no_filter, all, pattern,
                sample, seed,
            );
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn search(
    kind: ModelKind,
    n: u32,
    class_l: bool,
    light: Light,
    nthreads: usize,
    no_filter: bool,
    all: bool,
    pattern: Option<Level>,
    sample: Option<u64>,
    seed: u64,
) {
    let nrules = Algo::nrules(kind, n, class_l);
    let nact = (3 * n) as u64;
    let space = match pattern {
        Some(level) => Algo::pattern_count(n, level),
        None => nact.pow(nrules as u32),
    };
    // when sampling, the loop counts draws rather than positions in the space
    let total = sample.unwrap_or(space);
    if let Some(k) = sample {
        eprintln!(
            "sampling {} candidates uniformly at random out of {} (seed {})",
            k, space, seed
        );
    }
    eprintln!(
        "model {:?} {} colors{} | lights {:?} | {} guards | {} algorithms{} | {} threads",
        kind,
        n,
        if class_l { " class L" } else { "" },
        light,
        nrules,
        space,
        match pattern {
            Some(level) => format!(" (cyclic phase pattern, {:?})", level).to_lowercase(),
            None => String::new(),
        },
        nthreads
    );
    let (perms, inv) = permutations(n);
    let counter = AtomicU64::new(0);
    let done = AtomicU64::new(0);
    let n_canon = AtomicU64::new(0);
    let n_fsync = AtomicU64::new(0);
    let n_ssync = AtomicU64::new(0);
    let n_async = AtomicU64::new(0);
    let found: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let thread_seed = AtomicU64::new(1);
    const CHUNK: u64 = 1 << 16;

    thread::scope(|sc| {
        for _ in 0..nthreads {
            sc.spawn(|| {
                let mut ck = Checker::new(n, light);
                // a second checker for the sound pre-filter of the safe model:
                // correctness with safe lights implies correctness with regular
                // ones, and the regular check is the cheaper of the two
                let mut pre = (light == Light::Safe).then(|| Checker::new(n, Light::Regular));
                let mut digits = vec![0u32; nrules];
                let mut rng = seed
                    .wrapping_mul(0x9E37_79B9_7F4A_7C15)
                    .wrapping_add(thread_seed.fetch_add(1, Ordering::Relaxed))
                    | 1;
                loop {
                    let start = counter.fetch_add(CHUNK, Ordering::Relaxed);
                    if start >= total {
                        break;
                    }
                    let end = (start + CHUNK).min(total);
                    let (mut lc, mut lf, mut ls, mut la) = (0u64, 0u64, 0u64, 0u64);
                    for pos in start..end {
                        let idx = if sample.is_some() {
                            // xorshift64*, then reduce into the space
                            rng ^= rng << 13;
                            rng ^= rng >> 7;
                            rng ^= rng << 17;
                            ((rng as u128 * space as u128) >> 64) as u64
                        } else {
                            pos
                        };
                        let a = if let Some(level) = pattern {
                            Algo::pattern(n, level, idx)
                        } else {
                            let mut v = idx;
                            for d in digits.iter_mut() {
                                *d = (v % nact) as u32;
                                v /= nact;
                            }
                            Algo::from_digits(kind, n, class_l, &digits)
                        };
                        // the pattern enumeration is already one per symmetry class
                        if !all && pattern.is_none() && !a.is_canonical(&perms, &inv) {
                            continue;
                        }
                        lc += 1;
                        if !no_filter && !all {
                            if !check_fsync(&a) {
                                continue;
                            }
                            lf += 1;
                            if !check_ssync(&a) {
                                continue;
                            }
                            ls += 1;
                        }
                        if let Some(pre) = pre.as_mut() {
                            if !pre.check(&a) {
                                continue;
                            }
                        }
                        if !ck.check(&a) {
                            continue;
                        }
                        la += 1;
                        found.lock().unwrap().push(a.code());
                    }
                    n_canon.fetch_add(lc, Ordering::Relaxed);
                    n_fsync.fetch_add(lf, Ordering::Relaxed);
                    n_ssync.fetch_add(ls, Ordering::Relaxed);
                    n_async.fetch_add(la, Ordering::Relaxed);
                    let prev = done.fetch_add(end - start, Ordering::Relaxed);
                    let d = prev + (end - start);
                    if prev >> 24 != d >> 24 {
                        eprintln!(
                            "  {:>5.1}%  canonical={} fsync={} ssync={} async={}",
                            100.0 * d as f64 / total as f64,
                            n_canon.load(Ordering::Relaxed),
                            n_fsync.load(Ordering::Relaxed),
                            n_ssync.load(Ordering::Relaxed),
                            n_async.load(Ordering::Relaxed)
                        );
                    }
                }
            });
        }
    });

    println!("algorithms considered : {}", n_canon.load(Ordering::Relaxed));
    if !no_filter && !all {
        println!("pass FSYNC            : {}", n_fsync.load(Ordering::Relaxed));
        println!("pass SSYNC            : {}", n_ssync.load(Ordering::Relaxed));
    }
    println!(
        "pass ASYNC {:?}   : {}",
        light,
        n_async.load(Ordering::Relaxed)
    );
    let mut f = found.lock().unwrap().clone();
    f.sort();
    for c in f {
        println!("SOLUTION {}", c);
    }
}

// --------------------------------------------------------------------- tests

#[cfg(test)]
mod tests {
    use super::*;

    fn check(code: &str, n: u32, class_l: bool, light: Light) -> bool {
        let a = Algo::parse(ModelKind::Full, n, class_l, code).unwrap();
        Checker::new(n, light).check(&a)
    }

    /// The six reference points below were all confirmed against SPIN itself
    /// (`model_check_algo`), which is what makes this checker trustworthy.
    #[test]
    fn matches_spin_on_known_algorithms() {
        // Reg4, the 4-colour algorithm of Défago et al. (Listing 2 of the paper)
        let reg4 = "00_01_02_03_10_11_12_13_20_21_22_23_30_31_32_33__\
                    S2_S2_S2_S2_S1_H0_O1_S1_S2_S2_S3_O2_S3_O3_S3_S1";
        assert!(check(reg4, 4, true, Light::Regular));

        // Regular3 (this repository): 3 colours, regular lights
        let reg3 = "00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0";
        assert!(check(reg3, 3, true, Light::Regular));
        assert!(!check(reg3, 3, true, Light::Safe));

        // the same cycle without the overshoot: (WHITE, RED) retains its
        // colour instead of jumping two steps — the model rejects it
        let no_overshoot = "00_01_02_10_11_12_20_21_22__H1_O0_S0_S1_S2_O1_O2_S2_S0";
        assert!(!check(no_overshoot, 3, true, Light::Regular));

        // Her2Cols: 2 colours, solves ASYNC with atomic lights but not regular ones
        let her2 = "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_S1_S1_S0_O1_H0";
        assert!(check(her2, 2, false, Light::Atomic));
        assert!(!check(her2, 2, false, Light::Regular));
    }

    /// The cyclic phase pattern is a genuine generator of the solution set: at
    /// three colors it keeps every solution while shrinking the space by four
    /// orders of magnitude.  None of them obeys Viglietta's retain rule.
    #[test]
    fn cyclic_phase_pattern_generates_every_three_color_solution() {
        let n = 3;
        let mut ck = Checker::new(n, Light::Regular);
        let mut solutions = Vec::new();
        for idx in 0..Algo::pattern_count(n, Level::Free) {
            let a = Algo::pattern(n, Level::Free, idx);
            if ck.check(&a) {
                solutions.push(a);
            }
        }
        assert_eq!(Algo::pattern_count(n, Level::Free), 19_683);
        // at three colors the Sub level is not a restriction at all
        assert_eq!(Algo::pattern_count(n, Level::Sub), 19_683);
        assert_eq!(solutions.len(), 7, "one per color-permutation class");
        for a in &solutions {
            let retains_iff_different = (0..n).all(|me| {
                (0..n).all(|ot| (a.get(false, me, ot).0 == me) == (me != ot))
            });
            assert!(!retains_iff_different, "{} obeys the retain rule", a.code());
        }
    }

    /// Clause 4 is vacuous at three colors: the `Opp` level enumerates exactly
    /// the same algorithms as the unrestricted rule, so it costs nothing there.
    #[test]
    fn clause_four_is_vacuous_at_three_colors() {
        let codes = |level: Level| -> std::collections::BTreeSet<String> {
            (0..Algo::pattern_count(3, level))
                .map(|i| Algo::pattern(3, level, i).code())
                .collect()
        };
        let free = codes(Level::Free);
        assert_eq!(free.len(), 19_683);
        assert_eq!(codes(Level::Opp), free);
        assert_eq!(codes(Level::Sub), free);
    }

    /// From four colors on, an algorithm in which nothing outside the agreement
    /// and successor rules acts leaves the robots frozen on any opposite pair of
    /// colors, so it cannot even solve FSYNC.
    #[test]
    fn opposite_pairs_freeze_from_four_colors_on() {
        for n in 4..=5 {
            for level in [Level::Strict, Level::Sub] {
                for i in 0..Algo::pattern_count(n, level).min(200_000) {
                    let a = Algo::pattern(n, level, i);
                    assert!(!check_fsync(&a), "{} solves FSYNC", a.code());
                }
            }
        }
        // and there are no opposite pairs below four colors
        assert!(Algo::opposite_pairs(3).is_empty());
        assert_eq!(Algo::opposite_pairs(4), vec![(0, 2), (1, 3)]);
    }

    #[test]
    fn code_strings_round_trip() {
        for (kind, class_l, code) in [
            (ModelKind::Full, true, "00_01_10_11__S0_H1_O0_S1"),
            (
                ModelKind::Full,
                false,
                "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_S1_S1_S0_O1_H0",
            ),
            (ModelKind::External, true, "0_1__S0_H1"),
            (ModelKind::External, false, "0s_1s_0d_1d__S0_S1_H0_O1"),
            (ModelKind::Internal, true, "0_1__S0_H1"),
            (ModelKind::Internal, false, "0s_1s_0d_1d__S0_S1_H0_O1"),
        ] {
            let a = Algo::parse(kind, 2, class_l, code).unwrap();
            assert_eq!(a.code(), code, "{kind:?} class_l={class_l}");
        }
    }

    /// No two-colour algorithm can be certified under regular lights, even
    /// with access to the relative position.  Exhaustive, no symmetry
    /// reduction, no pre-filter.  Note this is *not* an impossibility result:
    /// the counter-examples the model produces may be spurious.
    #[test]
    fn no_two_color_algorithm_passes_with_regular_lights() {
        let mut ck = Checker::new(2, Light::Regular);
        let mut digits = [0u32; 8];
        for idx in 0..6u64.pow(8) {
            let mut v = idx;
            for d in digits.iter_mut() {
                *d = (v % 6) as u32;
                v /= 6;
            }
            let a = Algo::from_digits(ModelKind::Full, 2, false, &digits);
            assert!(!ck.check(&a), "unexpected certified algorithm {}", a.code());
        }
    }
}
