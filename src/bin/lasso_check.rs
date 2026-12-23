//! `lasso_check` — the UNDER-approximating ("sound NO") dual of `fast_check`.
//!
//! `fast_check` over-approximates the adversary: a PASS is a proof that the
//! algorithm solves rendezvous, a failure means nothing.  This binary does the
//! opposite.  Everything it explores is a *legal* execution of the exact
//! continuous model, so
//!
//! * `LIVELOCK` is a proof that the algorithm does **not** solve rendezvous;
//! * `UNKNOWN` means nothing at all — never that the algorithm works.
//!
//! Running the two together sorts an algorithm into YES (certified by
//! `fast_check`), NO (refuted here) or UNDECIDED (neither).
//!
//! # The model
//!
//! An exact transcription of `proof/flight_model.py`, i.e. of Section 2 of
//! `paper/two-colour-impossibility.tex`.  Positions are exact rationals; five
//! events per cycle (Look, BeginWrite, EndWrite, BeginMove, EndMove) with
//! `phase` naming the *next* event; a Look inside the other's write window may
//! read either colour (regular lights); a Look while the other is in flight may
//! find it at a sampled point of the segment it is traversing.  There is no
//! SAME/NEAR/FAR abstraction and no MISS: those are over-approximations and
//! would destroy the soundness of a NO.
//!
//! # Why a hit is sound
//!
//! Exactly the three lemmas of Section 3 of that paper.
//!
//! * **L1 (affine equivariance).**  Under rigid motion the transition relation
//!   commutes with `z -> alpha*z + beta`, `alpha != 0`, and `gathered` is
//!   preserved both ways.  So the search may work on the quotient by the affine
//!   group: a state is stored as the six coordinates `(pos, dest, land)` of the
//!   two robots translated so that the minimum is 0 and scaled so that the
//!   maximum is 1 — kept as six integers with gcd 1, the implicit denominator
//!   being the maximum.  Two configurations with the same key are affine images
//!   of one another.
//! * **L2 (loop iteration).**  A cycle in that quotient graph is a finite legal
//!   execution from `c` to `phi(c)`; if no configuration along it is gathered
//!   and each robot completes at least one cycle, it pumps to a fair
//!   gather-free infinite execution.  Each robot's phase advances by one step
//!   of a 5-cycle per event, so a robot that acts at all on a closed loop acts a
//!   multiple of 5 times and therefore performs an EndMove; the implementation
//!   nevertheless tests for EndMove edges directly.
//! * **L3 (apart-independence).**  With `--no-colocated` no Look ever observes
//!   the other robot at the looker's own position, so the co-located rules are
//!   never consulted and one hit refutes every filling of them.
//!
//! Everything that is *restricted* here only removes adversary power and so
//! keeps a NO sound: rigid motion, the seven sampled points of a flight
//! segment, the state budget, the coordinate-size cap, and (optionally)
//! forbidding co-located Looks.  Budget exhaustion reports UNKNOWN.
//!
//! # Order of work
//!
//! 1. **exact FSYNC** — a fully synchronous execution is a legal asynchronous
//!    one, and no Look in it overlaps a write, so an exact FSYNC livelock is a
//!    real livelock under any light consistency.  Deterministic, `n^2` states.
//! 2. **exact SSYNC** — same argument; `n^2` states, three successors each.
//! 3. **exact ASYNC** — bounded lasso search in the full model.
//!
//! Stages 1 and 2 never consult the co-located rules (at a round boundary both
//! robots are idle, so equal positions would already be a rendezvous), so their
//! verdicts are automatically independent of the co-located rules.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;

use clap::{Parser, Subcommand, ValueEnum};

use synth_lights::algorithm::{Action, Algorithm, Guard};
use synth_lights::common::{Color, Distance, Move};
use synth_lights::ModelKind;

// ------------------------------------------------------------------ algebra

const M_STAY: u32 = 0;
const M_HALF: u32 = 1;
const M_OTHER: u32 = 2;

/// Largest palette supported (same as `fast_check`).
const MAXCOLORS: usize = 8;

/// The algorithm, as a flat table indexed exactly as in `fast_check::Algo`, so
/// that code strings are interchangeable between the two binaries.
#[derive(Clone, Copy)]
struct Algo {
    kind: ModelKind,
    n: u32,
    class_l: bool,
    nc: [u8; 128],
    mv: [u8; 128],
}

impl Algo {
    fn new(kind: ModelKind, n: u32, class_l: bool) -> Self {
        Algo { kind, n, class_l, nc: [0; 128], mv: [0; 128] }
    }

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

    fn from_digits(kind: ModelKind, n: u32, class_l: bool, digits: &[u32]) -> Self {
        let mut a = Algo::new(kind, n, class_l);
        for (i, d) in digits.iter().enumerate() {
            a.nc[i] = (d % n) as u8;
            a.mv[i] = (d / n) as u8;
        }
        a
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

    fn code(self) -> String {
        self.to_algorithm().as_code()
    }

    /// Parse a code string; mirrors `fast_check::Algo::parse` exactly.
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

    /// Lexicographically smallest of its colour-permutation class?  Identical
    /// to `fast_check`'s test, so the two enumerate the same representatives.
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

#[derive(Clone, Copy, PartialEq, Eq, Debug, ValueEnum)]
pub enum Light {
    Atomic,
    Regular,
    Safe,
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
    has_fair_scc(ns, |s| succ[s])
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
    /// Successors that are gathered are dropped, as in `proof/l3_check.py`.
    fn succs(&self, a: &Algo, s: &St, i: usize, out: &mut Vec<Edge>) {
        let o = 1 - i;
        match s.ph(i) {
            PH_LOOK => {
                // colours a Look may read off the other robot
                let mut seen = [0u32; MAXCOLORS];
                let nseen: usize = {
                    let in_window = s.ph(o) == PH_EW && s.ncol(o) != s.col(o);
                    if !in_window {
                        seen[0] = s.col(o);
                        1
                    } else {
                        match self.light {
                            Light::Atomic => {
                                seen[0] = s.col(o);
                                1
                            }
                            Light::Regular => {
                                seen[0] = s.col(o);
                                seen[1] = s.ncol(o);
                                2
                            }
                            Light::Safe => {
                                for c in 0..self.n {
                                    seen[c as usize] = c;
                                }
                                self.n as usize
                            }
                        }
                    }
                };
                // positions a Look may find the other robot at
                let in_flight = s.ph(o) == PH_EM && s.land(o) != s.pos(o);
                let nsamp = if in_flight { SAMPLES.len() } else { 1 };
                let mask = self.flight_mask;
                let (po, lo) = (s.pos(o), s.land(o));
                let mycol = s.col(i);
                for si in 0..nsamp {
                    if mask & (1 << si) == 0 {
                        continue;
                    }
                    let k = SAMPLES[si];
                    // twelve times the observed position
                    let q = (12 - k) * po + k * lo;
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
    /// escalating state budgets for the ASYNC stage
    budgets: [usize; 3],
    nbudgets: usize,
    skip_sync: bool,
    skip_async: bool,
    /// skip the breadth-first pass (to measure the depth-first one alone)
    skip_bfs: bool,
    flight_mask: u8,
    /// skip the depth-first pass.  At large budgets it almost never wins (the
    /// breadth-first pass finds the short cycles) and it holds the fat `Edge`
    /// array, so dropping it is what makes a very large budget affordable.
    skip_dfs: bool,
    /// store two bits per edge instead of a whole `Edge` in the breadth-first
    /// pass: same graph, same test, about a quarter of the memory
    lean_bfs: bool,
    early_exit: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stage {
    Fsync,
    Ssync,
    /// the depth-first lasso search of the exact ASYNC model
    Async,
    /// the breadth-first graph-materialisation pass over the same model
    AsyncBfs,
    None,
}

/// The verdict of the dual checker, with the stage that produced it.
fn decide(sr: &mut Search, a: &Algo, o: &Opts) -> (Verdict, Stage, Stats) {
    if !o.skip_sync {
        if fsync_livelock(a) {
            return (Verdict::Livelock, Stage::Fsync, Stats::default());
        }
        if ssync_livelock(a) {
            return (Verdict::Livelock, Stage::Ssync, Stats::default());
        }
    }
    if o.skip_async {
        return (Verdict::Unknown, Stage::None, Stats::default());
    }
    let mut last = Stats::default();
    for b in 0..o.nbudgets {
        // depth-first first: it stops at the first lasso, usually long before
        // the component around it has been built
        if !o.skip_dfs {
        let (v, st) = sr.run(a, o.budgets[b]);
        last = st;
        if v == Verdict::Livelock {
            return (v, Stage::Async, st);
        }
        if !st.truncated && !st.capped {
            // the whole reachable graph was built and every SCC tested: a bigger
            // budget cannot help, and neither can the breadth-first pass.
            // `capped` must be checked too: a successor dropped by COORD_CAP
            // leaves a hole in the graph that no budget closes, so without it
            // "stage None" would wrongly read as "the model is exhausted".
            return (Verdict::Unknown, Stage::None, st);
        }
        }
        // the budget bit, so the depth-first pass saw only a sliver of the
        // graph.  Rebuild it breadth-first at the same budget and test every
        // SCC of *that* subgraph; the two see very different parts of the graph
        // once truncation is in play.
        if !o.skip_bfs {
            let (v, st) = sr.run_bfs(a, o.budgets[b], o.lean_bfs);
            last = st;
            if v == Verdict::Livelock {
                return (v, Stage::AsyncBfs, st);
            }
            if !st.truncated && !st.capped {
                return (Verdict::Unknown, Stage::None, st);
            }
        }
    }
    (Verdict::Unknown, Stage::None, last)
}

// ----------------------------------------------------------------------- CLI

#[derive(Parser, Debug)]
#[clap(author, version, about = "Under-approximating (sound-NO) dual of fast_check", long_about = None)]
#[allow(non_snake_case)]
struct Cli {
    #[clap(value_enum)]
    category: ModelKind,
    n_colors: u32,
    /// Limit to class L algorithms (no access to the relative position)
    #[clap(short = 'L')]
    class_L: bool,
    #[clap(long, value_enum, default_value = "regular")]
    light: Light,
    /// Forbid co-located Looks.  A hit then never consults the co-located rules,
    /// so by Lemma L3 it refutes every filling of them.
    #[clap(long)]
    no_colocated: bool,
    /// State budgets for the ASYNC stage, escalating (comma separated)
    #[clap(long, default_value = "1500,20000")]
    budgets: String,
    /// Skip the FSYNC and SSYNC stages (to measure the ASYNC stage alone)
    #[clap(long)]
    skip_sync: bool,
    /// Skip the ASYNC stage (to measure the cheap filters alone)
    #[clap(long)]
    skip_async: bool,
    /// Skip the breadth-first ASYNC pass, leaving only the depth-first one
    #[clap(long)]
    skip_bfs: bool,
    /// Skip the depth-first ASYNC pass, leaving only the breadth-first one.
    /// Only removes searching, so it can only lose NOs, never invent them.
    #[clap(long)]
    skip_dfs: bool,
    /// Compact edge storage in the breadth-first pass (~4x the budget per byte)
    #[clap(long)]
    lean_bfs: bool,
    /// Which of the seven sampled flight fractions (0=0, 1=1/4, 2=1/3, 3=1/2,
    /// 4=2/3, 5=3/4, 6=1) a Look may use, comma separated.  A subset only
    /// removes adversary moves, so a NO stays sound; the graph shrinks, so the
    /// budget reaches deeper.  Default: all seven.
    #[clap(long, default_value = "0,1,2,3,4,5,6")]
    flight_keep: String,
    /// Disable the O(1) back-edge lasso test, leaving only the fair-SCC test
    #[clap(long)]
    no_early_exit: bool,
    #[clap(subcommand)]
    command: Command,
}

#[derive(Subcommand, Debug)]
enum Command {
    /// Decide one algorithm given by its code string
    Verify {
        algorithm: String,
        /// print the lasso as an explicit certificate (JSON, replayable by
        /// proof/check_certificate.py for two-colour apart-rule-sets)
        #[clap(long)]
        certificate: bool,
    },
    /// Decide every algorithm of the model
    Search {
        #[clap(short = 'j', long)]
        threads: Option<usize>,
        /// Do not reduce by the colour-permutation symmetry
        #[clap(long)]
        all: bool,
        /// Print at most this many undecided algorithms
        #[clap(long, default_value = "200")]
        show: usize,
        /// Write every undecided code string to this file
        #[clap(long)]
        out: Option<String>,
    },
    /// Decide the algorithms whose code strings are listed on stdin
    List {
        /// also emit a JSON certificate array for every LIVELOCK
        #[clap(long)]
        certificate: bool,
    },
    /// Time the pipeline on a random sample of the space
    Bench {
        #[clap(long, default_value = "20000")]
        n: u64,
        #[clap(long, default_value = "1")]
        seed: u64,
    },
}

fn parse_budgets(s: &str) -> anyhow::Result<([usize; 3], usize)> {
    let mut b = [0usize; 3];
    let mut k = 0;
    for p in s.split(',') {
        if k == 3 {
            anyhow::bail!("at most three budgets");
        }
        b[k] = p.trim().parse()?;
        k += 1;
    }
    if k == 0 {
        anyhow::bail!("no budget given");
    }
    Ok((b, k))
}

fn main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    let n = cli.n_colors;
    if n == 0 || n as usize > MAXCOLORS {
        anyhow::bail!("number of colors must be between 1 and {}", MAXCOLORS);
    }
    let (budgets, nbudgets) = parse_budgets(&cli.budgets)?;
    let opts = Opts {
        light: cli.light,
        no_colocated: cli.no_colocated,
        budgets,
        nbudgets,
        skip_sync: cli.skip_sync,
        skip_async: cli.skip_async,
        skip_bfs: cli.skip_bfs,
        flight_mask: {
            let mut m = 1u8; // fraction 0 is also the not-in-flight reading
            for t in cli.flight_keep.split(',') {
                let t = t.trim();
                if t.is_empty() { continue; }
                let i: u32 = t.parse()?;
                if i as usize >= SAMPLES.len() {
                    anyhow::bail!("flight sample index {i} out of range 0..{}", SAMPLES.len() - 1);
                }
                m |= 1 << i;
            }
            m
        },
        skip_dfs: cli.skip_dfs,
        lean_bfs: cli.lean_bfs,
        early_exit: !cli.no_early_exit,
    };
    let mk = || Search::new(Model { capped: std::cell::Cell::new(false), n, light: opts.light, no_colocated: opts.no_colocated, flight_mask: opts.flight_mask, early_exit: opts.early_exit });

    match cli.command {
        Command::Verify { algorithm, certificate } => {
            let a = Algo::parse(cli.category, n, cli.class_L, &algorithm)?;
            let mut sr = mk();
            let t = std::time::Instant::now();
            let (v, stage, st) = decide(&mut sr, &a, &opts);
            let el = t.elapsed();
            println!("algorithm  : {}", a.code());
            println!("FSYNC exact: {}", if fsync_livelock(&a) { "LIVELOCK" } else { "-" });
            println!("SSYNC exact: {}", if ssync_livelock(&a) { "LIVELOCK" } else { "-" });
            println!(
                "verdict    : {}",
                match v {
                    Verdict::Livelock => format!("LIVELOCK (sound NO, from {stage:?})"),
                    Verdict::Unknown => "UNKNOWN (nothing proved)".to_string(),
                }
            );
            println!(
                "states     : {}{}   time {:?}",
                st.states,
                match (st.truncated, st.capped) {
                    (true, true) => " (truncated; COORD_CAP dropped successors)",
                    (true, false) => " (truncated)",
                    (false, true) => " (COORD_CAP dropped successors: NOT exhaustive)",
                    (false, false) => " (exhausted)",
                },
                el
            );
            if certificate {
                match witness(&a, &opts, n) {
                    Some(c) => println!("{}", cert_json(&a, &c)),
                    None => println!("(no explicit lasso extracted)"),
                }
            }
        }
        Command::List { certificate } => {
            use std::io::BufRead;
            let mut sr = mk();
            let stdin = std::io::stdin();
            let mut certs = Vec::new();
            for line in stdin.lock().lines() {
                let line = line?;
                let code = line.trim();
                if code.is_empty() || code.starts_with('#') {
                    continue;
                }
                let code = code.strip_prefix("SOLUTION ").unwrap_or(code).trim();
                let a = Algo::parse(cli.category, n, cli.class_L, code)?;
                let (v, stage, st) = decide(&mut sr, &a, &opts);
                if !certificate {
                    // `exh` marks a graph that really was exhausted, so the
                    // UNKNOWN is budget-independent; `trunc` and `cap` mark the
                    // two ways the explored graph can be a strict subgraph of
                    // the reachable one, where UNKNOWN means only "cut off".
                    println!(
                        "{:<9} {:<6} states={:<9} {:<5} {}",
                        match v {
                            Verdict::Livelock => "LIVELOCK",
                            Verdict::Unknown => "UNKNOWN",
                        },
                        format!("{stage:?}"),
                        st.states,
                        match (st.truncated, st.capped) {
                            (true, true) => "tcap",
                            (true, false) => "trunc",
                            (false, true) => "cap",
                            (false, false) => "exh",
                        },
                        code
                    );
                } else {
                    eprintln!(
                        "{:<9} {:<6} {}",
                        match v {
                            Verdict::Livelock => "LIVELOCK",
                            Verdict::Unknown => "UNKNOWN",
                        },
                        format!("{stage:?}"),
                        code
                    );
                    if v == Verdict::Livelock {
                        match witness(&a, &opts, n) {
                            Some(c) => certs.push(cert_json(&a, &c)),
                            None => certs.push(format!(
                                "{{\"error\": \"no lasso extracted\", \"code\": \"{code}\"}}"
                            )),
                        }
                    }
                }
            }
            if certificate {
                println!("[\n{}\n]", certs.join(",\n"));
            }
        }
        Command::Search { threads, all, show, out } => {
            search(
                cli.category,
                n,
                cli.class_L,
                &opts,
                threads.unwrap_or_else(num_cpus::get),
                all,
                show,
                out,
            );
        }
        Command::Bench { n: cnt, seed } => {
            bench(cli.category, n, cli.class_L, &opts, cnt, seed);
        }
    }
    Ok(())
}

// --------------------------------------------------------------------- sweep

#[allow(clippy::too_many_arguments)]
fn search(
    kind: ModelKind,
    n: u32,
    class_l: bool,
    opts: &Opts,
    nthreads: usize,
    all: bool,
    show: usize,
    out: Option<String>,
) {
    let nrules = Algo::nrules(kind, n, class_l);
    let nact = (3 * n) as u64;
    let space = nact.pow(nrules as u32);
    eprintln!(
        "model {:?} {} colors{} | lights {:?}{} | {} guards | {} algorithms | {} threads",
        kind,
        n,
        if class_l { " class L" } else { "" },
        opts.light,
        if opts.no_colocated { " | no co-located Look" } else { "" },
        nrules,
        space,
        nthreads
    );
    eprintln!("ASYNC state budgets {:?}", &opts.budgets[..opts.nbudgets]);
    let (perms, inv) = permutations(n);
    let counter = AtomicU64::new(0);
    let done = AtomicU64::new(0);
    let n_canon = AtomicU64::new(0);
    let n_fsync = AtomicU64::new(0);
    let n_ssync = AtomicU64::new(0);
    let n_async = AtomicU64::new(0);
    let n_bfs = AtomicU64::new(0);
    let n_unk = AtomicU64::new(0);
    let undecided: Mutex<Vec<String>> = Mutex::new(Vec::new());
    const CHUNK: u64 = 1 << 14;
    let t0 = std::time::Instant::now();

    thread::scope(|sc| {
        for _ in 0..nthreads {
            sc.spawn(|| {
                let mut sr = Search::new(Model {
                    capped: std::cell::Cell::new(false),
                    flight_mask: opts.flight_mask,
                    n,
                    light: opts.light,
                    no_colocated: opts.no_colocated,
                    early_exit: opts.early_exit,
                });
                let mut digits = vec![0u32; nrules];
                loop {
                    let start = counter.fetch_add(CHUNK, Ordering::Relaxed);
                    if start >= space {
                        break;
                    }
                    let end = (start + CHUNK).min(space);
                    let (mut lc, mut lf, mut ls, mut la, mut lb, mut lu) =
                        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
                    let mut local: Vec<String> = Vec::new();
                    for idx in start..end {
                        let mut v = idx;
                        for d in digits.iter_mut() {
                            *d = (v % nact) as u32;
                            v /= nact;
                        }
                        let a = Algo::from_digits(kind, n, class_l, &digits);
                        if !all && !a.is_canonical(&perms, &inv) {
                            continue;
                        }
                        lc += 1;
                        let (verdict, stage, _) = decide(&mut sr, &a, opts);
                        match (verdict, stage) {
                            (Verdict::Livelock, Stage::Fsync) => lf += 1,
                            (Verdict::Livelock, Stage::Ssync) => ls += 1,
                            (Verdict::Livelock, Stage::Async) => la += 1,
                            (Verdict::Livelock, Stage::AsyncBfs) => lb += 1,
                            // a Livelock must never reach this arm: every stage
                            // that can produce one is named above, and an
                            // unnamed one would be silently counted as
                            // undecided, which understates the NO side
                            (Verdict::Livelock, Stage::None) => unreachable!(
                                "a livelock with no stage: the accounting has \
                                 fallen out of step with the pipeline"
                            ),
                            (Verdict::Unknown, _) => {
                                lu += 1;
                                local.push(a.code());
                            }
                        }
                    }
                    n_canon.fetch_add(lc, Ordering::Relaxed);
                    n_fsync.fetch_add(lf, Ordering::Relaxed);
                    n_ssync.fetch_add(ls, Ordering::Relaxed);
                    n_async.fetch_add(la, Ordering::Relaxed);
                    n_bfs.fetch_add(lb, Ordering::Relaxed);
                    n_unk.fetch_add(lu, Ordering::Relaxed);
                    if !local.is_empty() {
                        undecided.lock().unwrap().extend(local);
                    }
                    let prev = done.fetch_add(end - start, Ordering::Relaxed);
                    let d = prev + (end - start);
                    if prev >> 23 != d >> 23 {
                        eprintln!(
                            "  {:>5.1}%  canonical={} NO(fsync)={} NO(ssync)={} NO(async-dfs)={} NO(async-bfs)={} undecided={}  [{:?}]",
                            100.0 * d as f64 / space as f64,
                            n_canon.load(Ordering::Relaxed),
                            n_fsync.load(Ordering::Relaxed),
                            n_ssync.load(Ordering::Relaxed),
                            n_async.load(Ordering::Relaxed),
                            n_bfs.load(Ordering::Relaxed),
                            n_unk.load(Ordering::Relaxed),
                            t0.elapsed(),
                        );
                    }
                }
            });
        }
    });

    let el = t0.elapsed();
    let canon = n_canon.load(Ordering::Relaxed);
    let (f, s, a2, b2, u) = (
        n_fsync.load(Ordering::Relaxed),
        n_ssync.load(Ordering::Relaxed),
        n_async.load(Ordering::Relaxed),
        n_bfs.load(Ordering::Relaxed),
        n_unk.load(Ordering::Relaxed),
    );
    println!("algorithms considered  : {canon}");
    println!("NO from exact FSYNC    : {f}");
    println!("NO from exact SSYNC    : {s}");
    println!("NO from exact ASYNC dfs: {a2}");
    println!("NO from exact ASYNC bfs: {b2}");
    println!("NO total               : {}", f + s + a2 + b2);
    println!("UNDECIDED by this tool : {u}");
    assert_eq!(f + s + a2 + b2 + u, canon, "the verdicts do not account for every algorithm");
    println!(
        "wall time              : {el:?}   ({:.2} us/algorithm)",
        el.as_secs_f64() * 1e6 / canon.max(1) as f64
    );
    let mut list = undecided.lock().unwrap().clone();
    list.sort();
    if let Some(p) = out {
        std::fs::write(&p, list.join("\n") + "\n").expect("write");
        println!("undecided codes written to {p}");
    }
    for c in list.iter().take(show) {
        println!("UNDECIDED {c}");
    }
    if list.len() > show {
        println!("... and {} more", list.len() - show);
    }
}

fn bench(kind: ModelKind, n: u32, class_l: bool, opts: &Opts, cnt: u64, seed: u64) {
    let nrules = Algo::nrules(kind, n, class_l);
    let nact = (3 * n) as u64;
    let space = nact.pow(nrules as u32);
    let mut sr = Search::new(Model { capped: std::cell::Cell::new(false), n, light: opts.light, no_colocated: opts.no_colocated, flight_mask: opts.flight_mask, early_exit: opts.early_exit });
    let mut digits = vec![0u32; nrules];
    let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut t_f = std::time::Duration::ZERO;
    let mut t_s = std::time::Duration::ZERO;
    let mut t_a = std::time::Duration::ZERO;
    let (mut nf, mut ns, mut na, mut nu) = (0u64, 0u64, 0u64, 0u64);
    let mut states_async = 0u64;
    let (mut by_backedge, mut by_scc) = (0u64, 0u64);
    for _ in 0..cnt {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let idx = ((rng as u128 * space as u128) >> 64) as u64;
        let mut v = idx;
        for d in digits.iter_mut() {
            *d = (v % nact) as u32;
            v /= nact;
        }
        let a = Algo::from_digits(kind, n, class_l, &digits);
        let t = std::time::Instant::now();
        let f = fsync_livelock(&a);
        t_f += t.elapsed();
        if f {
            nf += 1;
            continue;
        }
        let t = std::time::Instant::now();
        let s = ssync_livelock(&a);
        t_s += t.elapsed();
        if s {
            ns += 1;
            continue;
        }
        let t = std::time::Instant::now();
        let mut hit = false;
        let mut stt = Stats::default();
        for b in 0..opts.nbudgets {
            let (vv, st) = sr.run(&a, opts.budgets[b]);
            stt = st;
            if vv == Verdict::Livelock {
                hit = true;
                break;
            }
            if !st.truncated && !st.capped {
                break;
            }
        }
        t_a += t.elapsed();
        states_async += stt.states;
        if hit {
            na += 1;
            if stt.how == 1 {
                by_backedge += 1;
            } else {
                by_scc += 1;
            }
        } else {
            nu += 1;
        }
    }
    let us = |d: std::time::Duration, k: u64| {
        if k == 0 {
            0.0
        } else {
            d.as_secs_f64() * 1e6 / k as f64
        }
    };
    println!("sampled {cnt} algorithms of {space}");
    println!("  exact FSYNC : {:>9.3} us/algorithm over {} runs, {} NO", us(t_f, cnt), cnt, nf);
    println!(
        "  exact SSYNC : {:>9.3} us/algorithm over {} runs, {} NO",
        us(t_s, cnt - nf),
        cnt - nf,
        ns
    );
    let reached = cnt - nf - ns;
    println!(
        "  exact ASYNC : {:>9.3} us/algorithm over {} runs, {} NO, {} UNKNOWN, {:.0} states avg",
        us(t_a, reached),
        reached,
        na,
        nu,
        states_async as f64 / reached.max(1) as f64
    );
    println!(
        "                ASYNC hits: {} by the back-edge lasso test, {} only by the fair-SCC test",
        by_backedge, by_scc
    );
    let total = t_f + t_s + t_a;
    println!("  whole pipe  : {:>9.3} us/algorithm", us(total, cnt));
    println!(
        "  projection  : {:.1} s for 64,580,166 algorithms on one core",
        total.as_secs_f64() / cnt as f64 * 64_580_166.0
    );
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
fn witness(a: &Algo, opts: &Opts, n: u32) -> Option<Cert> {
    let m = Model { capped: std::cell::Cell::new(false), n, light: opts.light, no_colocated: opts.no_colocated, flight_mask: opts.flight_mask, early_exit: true };
    let limit = opts.budgets[opts.nbudgets - 1];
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
        let mut has = std::collections::HashMap::<u32, (bool, bool)>::new();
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
        for (c, (x, y)) in has {
            if x && y {
                target = Some(c);
                break;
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

// --------------------------------------------------------------------- tests

#[cfg(test)]
mod tests {
    use super::*;

    fn opts() -> Opts {
        Opts {
            light: Light::Regular,
            no_colocated: false,
            budgets: [1500, 20000, 0],
            nbudgets: 2,
            skip_sync: false,
            skip_async: false,
            skip_bfs: false,
            flight_mask: 0x7f,
            skip_dfs: false,
            lean_bfs: false,
            early_exit: true,
        }
    }

    fn verdict(code: &str, n: u32, class_l: bool, light: Light) -> Verdict {
        let a = Algo::parse(ModelKind::Full, n, class_l, code).unwrap();
        let mut o = opts();
        o.light = light;
        let mut sr = Search::new(Model { capped: std::cell::Cell::new(false), n, light, no_colocated: false, flight_mask: 0x7f, early_exit: true });
        decide(&mut sr, &a, &o).0
    }

    /// The seven three-colour regular-light solutions certified by `fast_check`
    /// must NEVER be refuted here: a NO on any of them would mean one of the two
    /// checkers is unsound.
    #[test]
    fn certified_three_colour_algorithms_are_not_refuted() {
        for code in [
            "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_H1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_O1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_S1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_H1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_O1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_S1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_S2_S0_S1_H2_H0_O2_S2_S0",
        ] {
            assert_eq!(
                verdict(code, 3, true, Light::Regular),
                Verdict::Unknown,
                "dual checker refutes a certified algorithm: {code}"
            );
        }
    }

    /// Her2Cols solves rendezvous with atomic lights; it must not be refuted
    /// under atomic lights, and it is refuted under regular ones.
    #[test]
    fn two_colour_atomic_winner_survives_atomic_and_falls_to_regular() {
        let her2 = "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_S1_S1_S0_O1_H0";
        assert_eq!(verdict(her2, 2, false, Light::Atomic), Verdict::Unknown);
        assert_eq!(verdict(her2, 2, false, Light::Regular), Verdict::Livelock);
    }

    /// Reg4 and Regular3 solve rendezvous with regular lights.
    #[test]
    fn known_solutions_are_not_refuted() {
        let reg4 = "00_01_02_03_10_11_12_13_20_21_22_23_30_31_32_33__\
                    S2_S2_S2_S2_S1_H0_O1_S1_S2_S2_S3_O2_S3_O3_S3_S1";
        assert_eq!(verdict(reg4, 4, true, Light::Regular), Verdict::Unknown);
        let reg3 = "00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0";
        assert_eq!(verdict(reg3, 3, true, Light::Regular), Verdict::Unknown);
        // the same without the overshoot fails; the dual checker refutes it
        let no_overshoot = "00_01_02_10_11_12_20_21_22__H1_O0_S0_S1_S2_O1_O2_S2_S0";
        assert_eq!(verdict(no_overshoot, 3, true, Light::Regular), Verdict::Livelock);
    }

    /// The exact FSYNC and SSYNC filters never consult the co-located rules,
    /// so their verdict cannot depend on them.
    #[test]
    fn sync_filters_ignore_colocated_rules() {
        let base = "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_S1_S1_S1_S0_O1_H0";
        let a = Algo::parse(ModelKind::Full, 2, false, base).unwrap();
        let (f, s) = (fsync_livelock(&a), ssync_livelock(&a));
        for d0 in 0..6u32 {
            for d1 in 0..6u32 {
                let mut b = a;
                b.nc[0] = (d0 % 2) as u8;
                b.mv[0] = (d0 / 2) as u8;
                b.nc[3] = (d1 % 2) as u8;
                b.mv[3] = (d1 / 2) as u8;
                assert_eq!(fsync_livelock(&b), f);
                assert_eq!(ssync_livelock(&b), s);
            }
        }
    }

    /// The affine quotient must identify a configuration with its images, and
    /// transient co-location must not count as a rendezvous.
    #[test]
    fn transient_colocation_is_not_gathered() {
        // both at the same point, but robot 1 still owes a move elsewhere
        let mut s = St { d: 0, v: [0, 0, 0, 0, 2, 0] };
        s.set(0, 0, PH_LOOK, 0);
        s.set(1, 0, PH_BW, 0);
        assert!(!s.gathered());
        // the same with the pending destination at the common point
        let mut t = St { d: 0, v: [0, 0, 0, 0, 0, 0] };
        t.set(0, 0, PH_LOOK, 0);
        t.set(1, 0, PH_BW, 0);
        assert!(t.gathered());
    }
}
