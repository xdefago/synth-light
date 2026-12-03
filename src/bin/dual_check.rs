//! `dual_check` — an **under-approximating** ("dual") model checker for the
//! two-robot rendezvous model of this project.
//!
//! # What it is for
//!
//! `fast_check` is a *conservative over-approximation* of the adversary:
//!
//! ```text
//!     fast_check says PASS  =>  the algorithm provably solves rendezvous
//!     fast_check says fail  =>  nothing follows
//! ```
//!
//! `dual_check` is its dual.  It exhibits *concrete* executions of the exact
//! model, so
//!
//! ```text
//!     dual_check says NO       =>  the algorithm provably does NOT solve rendezvous
//!     dual_check says UNKNOWN  =>  nothing follows
//! ```
//!
//! Running both sorts every algorithm into `YES` (certified by `fast_check`),
//! `NO` (refuted here) and `UNDECIDED` (neither).  `YES` and `NO` must be
//! disjoint; an algorithm in both would mean one of the two checkers is unsound.
//!
//! **Never read a `UNKNOWN` as "the algorithm works".**  The only positive
//! statement this binary can make is the negative one.
//!
//! # The model
//!
//! This is a Rust port of `proof/flight_model.py`, generalised from two colours
//! to `n`, and of the reachable-graph + Tarjan search of `proof/l3_check.py` and
//! `proof/full_sweep.py`.  It is the model written up in
//! `paper/two-colour-impossibility.tex`, Section 2:
//!
//! * a robot state is `(pos, col, phase, ncol, dest, land)` with `pos, dest,
//!   land` exact rationals and `phase` naming the *next* event among
//!   `Look, BeginWrite, EndWrite, BeginMove, EndMove`;
//! * `Col(o)` — the colours a Look may read — is `{col}` except inside the
//!   write window (`phase = EndWrite`), where regular lights give `{col, ncol}`
//!   and safe lights give every colour;
//! * `Pos(o)` — where a Look may find `o` — is `{pos}` except in flight
//!   (`phase = EndMove`), where it is the segment `[pos, land]`, here *sampled*
//!   at finitely many fractions;
//! * `gathered` is Definition 3.6 of the note, deliberately generous to the
//!   algorithm: a pending destination equal to the common point does not count
//!   as a pending move.
//!
//! # Why a `NO` is a real `NO`
//!
//! Exactly the three lemmas of `paper/two-colour-impossibility.tex`, Section 3.
//!
//! * **L1 (affine equivariance).**  Under *rigid* motion the transition
//!   relation commutes with `z -> alpha*z + beta` for `alpha != 0`, and
//!   `gathered` is preserved in both directions.  This binary only ever uses
//!   rigid motion, which is the hypothesis L1 needs (with a fixed non-rigid
//!   `delta` the `BeginMove` constraint is not scale-invariant and L1 fails).
//!   L1 is what makes the quotient below sound: states are identified up to
//!   `z -> alpha*z + beta` with `alpha > 0` (translate the minimum of the six
//!   coordinates to 0 and scale the span to 1 — `norm_scaled` of
//!   `proof/flight_model.py`).  A cycle in the quotient graph therefore lifts
//!   to a concrete finite execution from `c` to `phi(c)`.
//! * **L2 (loop iteration).**  Such a finite execution, gather-free and giving
//!   each robot a complete cycle, pumps to a fair gather-free *infinite*
//!   execution.  The search reports a strongly connected component of the
//!   reachable graph that carries an edge of robot 0 and an edge of robot 1;
//!   a closed walk through both is such an execution.  (One edge of robot `i`
//!   inside a cycle forces all five of `i`'s phase transitions, hence an
//!   `EndMove`, because the phase is part of the state and must return.)
//! * **L3 (apart-independence)** is *not* used here: this binary checks one
//!   fully specified algorithm at a time and consults its own co-located rules,
//!   which only gives the adversary more moves.
//!
//! Every restriction below shrinks the adversary, so it can only lose
//! completeness, never soundness:
//!
//! * rigid motion (every commanded move completes);
//! * sampling the flight segment at finitely many fractions — each sampled
//!   point is a position the robot really occupies;
//! * a bound on the number of explored states: exceeding it *drops the edge*
//!   and marks the run truncated;
//! * a bound on the size of the integer coordinates: exceeding it drops the
//!   edge and marks the run truncated.
//!
//! A truncated run that finds no cycle reports `UNKNOWN`, never `NO`.
//!
//! Nothing here uses the `MISS` abstraction of `src/bin/fast_check.rs` or any
//! `SAME/NEAR/FAR` abstraction of position: those are over-approximations and
//! would destroy the soundness of a `NO`.
//!
//! # Stages, cheapest first
//!
//! | stage | model | size |
//! |---|---|---|
//! | `fsync` | fully synchronous rounds, exact positions | `2n^2` states |
//! | `ssync` | semi-synchronous rounds, exact positions | `2n^2` states |
//! | `async` | the full asynchronous flight model | bounded |
//!
//! FSYNC and SSYNC schedules are particular ASYNC schedules in which no Look
//! ever overlaps a colour write or a flight, so an *exact* FSYNC or SSYNC
//! livelock is already a real livelock.  They are handled analytically (see
//! `sync_graph`) and cost a few hundred nanoseconds.
//!
//! # Position representation
//!
//! Every reachable coordinate is a rational whose denominator is a product of
//! the halvings of `ToHalf` and the denominators of the flight fractions.  The
//! quotient of L1 makes the denominator irrelevant: after translating the
//! minimum to 0 the six coordinates are `b_i / M` with `M = max b_i`, so the
//! state is faithfully represented by the **integer tuple `(b_i)` reduced by
//! its gcd**, with no denominator stored at all.  Arithmetic is done in `i128`
//! on a common denominator, and a coordinate exceeding `--max-coord-bits`
//! (default 59, so everything fits in `i64` with room for the scaling) drops
//! the edge and marks the run truncated.  Only four coordinates are stored:
//! under rigid motion `land` is `pos` before `EndMove` and `dest` at it, and
//! `dest = pos` while idle, so `land` never widens the span.

use std::io::Write as _;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;

use clap::{Parser, Subcommand, ValueEnum};

use synth_lights::algorithm::{Action, Algorithm, Guard};
use synth_lights::common::{Color, Distance, Move};
use synth_lights::ModelKind;

// ------------------------------------------------------------------ algorithm
//
// Same encoding as `src/bin/fast_check.rs`, so that code strings, the guard
// order and the colour-permutation canonical form agree exactly.

const M_STAY: u32 = 0;
const M_HALF: u32 = 1;
const M_OTHER: u32 = 2;

const MAXCOLORS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug, ValueEnum)]
pub enum Light {
    /// atomic lights: a Look never sees a colour in transition
    Atomic,
    /// regular lights: inside the write window a Look sees the old or the new
    /// colour, the adversary choosing
    Regular,
    /// safe lights: inside the write window a Look sees any colour
    Safe,
}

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

    /// Parse a code string; mirrors `Algo::parse` of `fast_check`.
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

    /// Lexicographically smallest of its colour-permutation class?  Permuting
    /// colours is a symmetry of the model (initial colours range over every
    /// colour), so quotienting by it is sound in both directions: a livelock of
    /// the representative transports to a livelock of every member.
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
    let mut out = Vec::new();
    let mut cur: Vec<u32> = (0..n).collect();
    rec(&mut cur, 0, &mut out);
    out.sort();
    let inv: Vec<Vec<u32>> = out
        .iter()
        .map(|p| {
            let mut q = vec![0u32; n as usize];
            for (i, &v) in p.iter().enumerate() {
                q[v as usize] = i as u32;
            }
            q
        })
        .collect();
    (out, inv)
}

// -------------------------------------------------------------- exact model

/// `phase` names the *next* event the robot will perform.
const P_LOOK: u8 = 0;
const P_BW: u8 = 1;
const P_EW: u8 = 2;
const P_BM: u8 = 3;
const P_EM: u8 = 4;

/// A configuration.  `pos` and `dest` are integer numerators over a common
/// denominator that is never stored: the state is only ever compared after
/// `normalise`, which is the affine quotient of Lemma L1.
///
/// `land` is not stored.  Under rigid motion `BeginMove` sets `land = dest`,
/// so `land = dest` exactly at phase `EndMove` and `land = pos` before it;
/// while idle `dest = pos` as well.  In every case `land` lies in
/// `{pos, dest}`, so it never changes the minimum or the maximum of the six
/// coordinates and `norm_scaled` of `proof/flight_model.py` agrees.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Conf {
    pos: [i64; 2],
    dest: [i64; 2],
    col: [u8; 2],
    ncol: [u8; 2],
    ph: [u8; 2],
}

impl Conf {
    #[inline(always)]
    fn land(&self, i: usize) -> i64 {
        if self.ph[i] == P_EM {
            self.dest[i]
        } else {
            self.pos[i]
        }
    }

    /// Definition 3.6 of the note: both robots at the same point, and neither
    /// owes a move to anywhere else.  Generous to the algorithm on purpose.
    #[inline(always)]
    fn gathered(&self) -> bool {
        if self.pos[0] != self.pos[1] {
            return false;
        }
        let p = self.pos[0];
        for i in 0..2 {
            // pi(r) = bottom when idle, land at EndMove, dest otherwise;
            // land = dest at EndMove under rigid motion.
            if self.ph[i] != P_LOOK && self.dest[i] != p {
                return false;
            }
        }
        true
    }

    #[inline(always)]
    fn hash(&self) -> u64 {
        let mut h = 0xcbf2_9ce4_8422_2325u64;
        let mix = |h: u64, v: u64| {
            let mut x = h ^ v;
            x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
            x ^= x >> 33;
            x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
            x ^ (x >> 29)
        };
        for i in 0..2 {
            h = mix(h, self.pos[i] as u64);
            h = mix(h, self.dest[i] as u64);
        }
        let tag = (self.col[0] as u64)
            | (self.col[1] as u64) << 8
            | (self.ncol[0] as u64) << 16
            | (self.ncol[1] as u64) << 24
            | (self.ph[0] as u64) << 32
            | (self.ph[1] as u64) << 40;
        mix(h, tag)
    }
}

#[inline(always)]
fn gcd128(mut a: i128, mut b: i128) -> i128 {
    if a < 0 {
        a = -a;
    }
    if b < 0 {
        b = -b;
    }
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Canonical representative of the affine class (Lemma L1, restricted to
/// `alpha > 0`): translate the minimum of the coordinates to 0, then divide the
/// whole tuple by its gcd.  Since the maximum coordinate is the span, the
/// denominator is recoverable from the tuple and need not be stored.
///
/// Returns `false` when a coordinate exceeds the budget; the caller must then
/// drop the edge and mark the run truncated.
#[inline]
fn normalise(v: &mut [i128; 4], maxc: i128) -> bool {
    let mut lo = v[0];
    for &x in v.iter() {
        if x < lo {
            lo = x;
        }
    }
    let mut g: i128 = 0;
    for x in v.iter_mut() {
        *x -= lo;
        g = gcd128(g, *x);
    }
    if g > 1 {
        for x in v.iter_mut() {
            *x /= g;
        }
    }
    v.iter().all(|&x| x <= maxc)
}

/// The fractions of the flight segment at which a Look may catch a robot.
/// Every one of them is a position the robot really occupies, so any finite
/// subset is sound; a bigger set only gives the adversary more moves.
#[derive(Clone, Copy, PartialEq, Eq, Debug, ValueEnum)]
pub enum Samples {
    /// no in-flight observation: a Look finds the robot where it took off
    None,
    /// take-off and landing point
    Ends,
    /// take-off, midpoint, landing point
    Mid,
    /// the seven fractions of `proof/flight_model.py`
    Seven,
    /// thirteen fractions (eighths, thirds, sixths)
    Thirteen,
}

impl Samples {
    fn set(self) -> &'static [(i64, i64)] {
        match self {
            Samples::None => &[(0, 1)],
            Samples::Ends => &[(0, 1), (1, 1)],
            Samples::Mid => &[(0, 1), (1, 2), (1, 1)],
            Samples::Seven => &[(0, 1), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (1, 1)],
            Samples::Thirteen => &[
                (0, 1),
                (1, 8),
                (1, 6),
                (1, 4),
                (1, 3),
                (3, 8),
                (1, 2),
                (5, 8),
                (2, 3),
                (3, 4),
                (5, 6),
                (7, 8),
                (1, 1),
            ],
        }
    }
}

// ------------------------------------------------------- exploration engine

/// Result of one stage.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    /// a fair gather-free strongly connected component was exhibited: the
    /// algorithm provably does not solve rendezvous
    No,
    /// the search came back empty but was cut short (state budget, coordinate
    /// budget): nothing follows
    Unknown,
    /// the search exhausted this model and found nothing: still nothing
    /// follows, since the model under-approximates the adversary
    NoneFound,
}

struct Explorer {
    /// hash table: open addressing with a generation tag, so clearing between
    /// algorithms is O(1)
    mask: usize,
    tag: Vec<u32>,
    slot: Vec<u32>,
    gen: u32,
    states: Vec<Conf>,
    edge_to: Vec<u32>,
    edge_lab: Vec<u8>,
    edge_start: Vec<u32>,
    // Tarjan scratch
    index: Vec<u32>,
    low: Vec<u32>,
    on: Vec<bool>,
    comp: Vec<u32>,
    stack: Vec<u32>,
    work: Vec<(u32, u32)>,
    members: Vec<u32>,
    // successor scratch
    succ: Vec<Conf>,
}

impl Explorer {
    fn new(limit: usize) -> Self {
        let cap = (limit.max(16) * 2).next_power_of_two();
        Explorer {
            mask: cap - 1,
            tag: vec![0; cap],
            slot: vec![0; cap],
            gen: 0,
            states: Vec::with_capacity(limit),
            edge_to: Vec::new(),
            edge_lab: Vec::new(),
            edge_start: Vec::new(),
            index: Vec::new(),
            low: Vec::new(),
            on: Vec::new(),
            comp: Vec::new(),
            stack: Vec::new(),
            work: Vec::new(),
            members: Vec::new(),
            succ: Vec::with_capacity(64),
        }
    }

    #[inline]
    fn lookup(&mut self, c: &Conf) -> Result<u32, usize> {
        let mut i = (c.hash() as usize) & self.mask;
        loop {
            if self.tag[i] != self.gen {
                return Err(i);
            }
            let j = self.slot[i] as usize;
            if self.states[j] == *c {
                return Ok(self.slot[i]);
            }
            i = (i + 1) & self.mask;
        }
    }

    #[inline]
    fn occupy(&mut self, i: usize, c: Conf) -> u32 {
        let id = self.states.len() as u32;
        self.states.push(c);
        self.tag[i] = self.gen;
        self.slot[i] = id;
        id
    }

    fn reset(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            // wrapped: the tags are stale, wipe them once
            for t in self.tag.iter_mut() {
                *t = 0;
            }
            self.gen = 1;
        }
        self.states.clear();
        self.edge_to.clear();
        self.edge_lab.clear();
        self.edge_start.clear();
    }

    /// Build the reachable quotient graph of the full asynchronous flight model
    /// and look for a fair gather-free strongly connected component.
    fn async_stage(
        &mut self,
        a: &Algo,
        light: Light,
        samples: &[(i64, i64)],
        limit: usize,
        maxc: i128,
    ) -> Verdict {
        self.reset();
        let n = a.n;
        // Initial configurations (Section 2.1 of the note): both robots idle,
        // ncol = col, dest = land = pos, and the two positions distinct.  Only
        // pos0 < pos1 is listed: the reflection z -> -z of Lemma L1 maps the
        // other order onto it with the colours unchanged.
        for c0 in 0..n as u8 {
            for c1 in 0..n as u8 {
                let c = Conf {
                    pos: [0, 1],
                    dest: [0, 1],
                    col: [c0, c1],
                    ncol: [c0, c1],
                    ph: [P_LOOK, P_LOOK],
                };
                if let Err(i) = self.lookup(&c) {
                    self.occupy(i, c);
                }
            }
        }
        let mut truncated = false;
        let mut qi = 0usize;
        while qi < self.states.len() {
            let cur = self.states[qi];
            self.edge_start.push(self.edge_to.len() as u32);
            for i in 0..2usize {
                let mut scratch = std::mem::take(&mut self.succ);
                scratch.clear();
                if !successors(a, light, samples, &cur, i, maxc, &mut scratch) {
                    truncated = true;
                }
                for k in 0..scratch.len() {
                    let nxt = scratch[k];
                    if nxt.gathered() {
                        continue;
                    }
                    let id = match self.lookup(&nxt) {
                        Ok(id) => id,
                        Err(h) => {
                            if self.states.len() >= limit {
                                truncated = true;
                                continue;
                            }
                            self.occupy(h, nxt)
                        }
                    };
                    self.edge_to.push(id);
                    self.edge_lab.push(i as u8);
                }
                self.succ = scratch;
            }
            qi += 1;
        }
        self.edge_start.push(self.edge_to.len() as u32);
        if self.fair_scc() {
            Verdict::No
        } else if truncated {
            Verdict::Unknown
        } else {
            Verdict::NoneFound
        }
    }

    /// Tarjan.  Returns true as soon as a strongly connected component is found
    /// that carries an internal edge of robot 0 and an internal edge of robot 1
    /// (Lemma L2's fairness requirement: inside a cycle one edge of robot `i`
    /// forces all five of `i`'s phase transitions, hence an `EndMove`).
    fn fair_scc(&mut self) -> bool {
        let n = self.states.len();
        self.index.clear();
        self.index.resize(n, u32::MAX);
        self.low.clear();
        self.low.resize(n, 0);
        self.on.clear();
        self.on.resize(n, false);
        self.comp.clear();
        self.comp.resize(n, u32::MAX);
        self.stack.clear();
        self.work.clear();
        let mut ctr = 0u32;
        let mut ncomp = 0u32;
        for s in 0..n {
            if self.index[s] != u32::MAX {
                continue;
            }
            self.work.push((s as u32, self.edge_start[s]));
            self.index[s] = ctr;
            self.low[s] = ctr;
            ctr += 1;
            self.stack.push(s as u32);
            self.on[s] = true;
            while let Some(&(v, ei)) = self.work.last() {
                let vu = v as usize;
                let end = self.edge_start[vu + 1];
                let mut recursed = false;
                let mut e = ei;
                while e < end {
                    let w = self.edge_to[e as usize] as usize;
                    if self.index[w] == u32::MAX {
                        *self.work.last_mut().unwrap() = (v, e + 1);
                        self.index[w] = ctr;
                        self.low[w] = ctr;
                        ctr += 1;
                        self.stack.push(w as u32);
                        self.on[w] = true;
                        self.work.push((w as u32, self.edge_start[w]));
                        recursed = true;
                        break;
                    } else if self.on[w] {
                        if self.index[w] < self.low[vu] {
                            self.low[vu] = self.index[w];
                        }
                    }
                    e += 1;
                }
                if recursed {
                    continue;
                }
                *self.work.last_mut().unwrap() = (v, end);
                if self.low[vu] == self.index[vu] {
                    self.members.clear();
                    loop {
                        let w = self.stack.pop().unwrap();
                        self.on[w as usize] = false;
                        self.comp[w as usize] = ncomp;
                        self.members.push(w);
                        if w == v {
                            break;
                        }
                    }
                    let mut labs = 0u8;
                    for &m in self.members.iter() {
                        let mu = m as usize;
                        for e in self.edge_start[mu]..self.edge_start[mu + 1] {
                            let w = self.edge_to[e as usize] as usize;
                            if self.comp[w] == ncomp {
                                labs |= 1 << self.edge_lab[e as usize];
                            }
                        }
                    }
                    ncomp += 1;
                    if labs == 3 {
                        return true;
                    }
                }
                self.work.pop();
                if let Some(&(p, _)) = self.work.last() {
                    if self.low[vu] < self.low[p as usize] {
                        self.low[p as usize] = self.low[vu];
                    }
                }
            }
        }
        false
    }
}

/// Legal successors of advancing robot `i` by one event, in the exact model.
/// Returns `false` when at least one successor had to be dropped because a
/// coordinate exceeded the budget (the caller then marks the run truncated);
/// the successors it did produce are always legal.
fn successors(
    a: &Algo,
    light: Light,
    samples: &[(i64, i64)],
    c: &Conf,
    i: usize,
    maxc: i128,
    out: &mut Vec<Conf>,
) -> bool {
    let o = 1 - i;
    match c.ph[i] {
        P_LOOK => {
            let mut ok = true;
            // Col(o): the colours this Look may read off the other robot.
            let mut seen = [0u8; MAXCOLORS];
            let nseen: usize = if c.ph[o] != P_EW {
                seen[0] = c.col[o];
                1
            } else {
                match light {
                    Light::Atomic => {
                        seen[0] = c.col[o];
                        1
                    }
                    Light::Regular => {
                        seen[0] = c.col[o];
                        if c.ncol[o] != c.col[o] {
                            seen[1] = c.ncol[o];
                            2
                        } else {
                            1
                        }
                    }
                    Light::Safe => {
                        for k in 0..a.n as usize {
                            seen[k] = k as u8;
                        }
                        a.n as usize
                    }
                }
            };
            // Pos(o): where this Look may find the other robot.  In flight the
            // segment is sampled; otherwise it is the single point `pos`.
            let in_flight = c.ph[o] == P_EM && c.dest[o] != c.pos[o];
            let frac: &[(i64, i64)] = if in_flight { samples } else { &[(0, 1)] };
            for &(tn, td) in frac {
                // Work on a common denominator scaled by `2 * td`: the `td`
                // carries the flight fraction, the 2 carries `ToHalf`.
                let sc = 2i128 * td as i128;
                let base = [
                    c.pos[0] as i128 * sc,
                    c.dest[0] as i128 * sc,
                    c.pos[1] as i128 * sc,
                    c.dest[1] as i128 * sc,
                ];
                // p = pos_o + (tn/td) * (land_o - pos_o), scaled by 2*td.
                // land_o = dest_o at phase EndMove, which is the only phase
                // with `in_flight`.
                let p = c.pos[o] as i128 * sc
                    + 2 * tn as i128 * ((c.land(o) - c.pos[o]) as i128);
                let mypos = c.pos[i] as i128 * sc;
                let same = mypos == p;
                for &gamma in seen.iter().take(nseen) {
                    let (ncol, mv) = a.get(same, c.col[i] as u32, gamma as u32);
                    let d = match mv {
                        M_STAY => mypos,
                        M_HALF => (mypos + p) / 2,
                        _ => p,
                    };
                    let mut v = base;
                    v[2 * i + 1] = d;
                    if !normalise(&mut v, maxc) {
                        ok = false;
                        continue;
                    }
                    let mut nx = *c;
                    nx.pos[0] = v[0] as i64;
                    nx.dest[0] = v[1] as i64;
                    nx.pos[1] = v[2] as i64;
                    nx.dest[1] = v[3] as i64;
                    nx.ncol[i] = ncol as u8;
                    nx.ph[i] = P_BW;
                    out.push(nx);
                }
            }
            ok
        }
        P_BW => {
            let mut nx = *c;
            nx.ph[i] = P_EW;
            out.push(nx);
            true
        }
        P_EW => {
            let mut nx = *c;
            nx.col[i] = nx.ncol[i];
            nx.ph[i] = P_BM;
            out.push(nx);
            true
        }
        P_BM => {
            // rigid motion: land = dest, which `Conf::land` encodes
            let mut nx = *c;
            nx.ph[i] = P_EM;
            out.push(nx);
            true
        }
        _ => {
            let mut nx = *c;
            nx.pos[i] = nx.dest[i];
            nx.ph[i] = P_LOOK;
            out.push(nx);
            true
        }
    }
}

// ------------------------------------------------------------ FSYNC / SSYNC
//
// A fully synchronous round is the asynchronous event sequence
//
//     Look_0, Look_1, BW_0, EW_0, BM_0, EM_0, BW_1, EW_1, BM_1, EM_1
//
// and a semi-synchronous round activating robot `i` alone is
//
//     Look_i, BW_i, EW_i, BM_i, EM_i.
//
// Both are legal asynchronous executions, so a livelock found here is a real
// one.  In both, the Looks happen while the other robot is idle: no Look ever
// overlaps a write window or a flight, so the light semantics and the flight
// sampling play no part and the result holds for atomic, regular and safe
// lights alike.
//
// At a round boundary both robots are idle with `dest = pos`, so the whole
// position part of the state is the *order* of the two positions: by Lemma L1
// every such configuration is affinely equivalent to `pos = (0, 1)` or to
// `pos = (1, 0)`.  The state space is therefore `2 n^2`, and the arithmetic
// below is over the doubled coordinates `{0, 2}` so that `ToHalf` lands on 1.
//
// Gather-freedom: positions only change at an `EndMove`.  In the FSYNC round
// the configuration after `EM_0` is gathered iff `d0 = pos_1 = d1`, which also
// makes the configuration after `EM_1` gathered; the configuration after
// `EM_1` is gathered iff `d0 = d1`.  So the round is gather-free iff
// `d0 != d1`.  In the SSYNC round of robot `i`, the only gatherable
// configuration is the one after `EM_i`, gathered iff `d_i = pos_{1-i}`.

/// `2 n^2` nodes: `(side, c0, c1)` with `side = 0` for `pos0 < pos1`.
/// Successors are the FSYNC round (label: both robots) and, when `ssync` is
/// set, the two single activations.
fn sync_graph(a: &Algo, ssync: bool) -> bool {
    let n = a.n as usize;
    let ns = 2 * n * n;
    let enc = |side: usize, c0: usize, c1: usize| (side * n + c0) * n + c1;
    let mut to: Vec<[u32; 3]> = vec![[0; 3]; ns];
    let mut lab: Vec<[u8; 3]> = vec![[0; 3]; ns];
    let mut cnt: Vec<usize> = vec![0; ns];
    for side in 0..2usize {
        let p = if side == 0 { [0i32, 2] } else { [2i32, 0] };
        for c0 in 0..n {
            for c1 in 0..n {
                let s = enc(side, c0, c1);
                let col = [c0 as u32, c1 as u32];
                let mut act = [(0u32, 0u32); 2];
                for i in 0..2 {
                    // positions differ at a round boundary, so the rule
                    // consulted is the apart one
                    act[i] = a.get(false, col[i], col[1 - i]);
                }
                let dest = |i: usize| -> i32 {
                    match act[i].1 {
                        M_STAY => p[i],
                        M_HALF => (p[i] + p[1 - i]) / 2,
                        _ => p[1 - i],
                    }
                };
                let (d0, d1) = (dest(0), dest(1));
                // FSYNC round
                if d0 != d1 {
                    let ns2 = enc(
                        if d0 < d1 { 0 } else { 1 },
                        act[0].0 as usize,
                        act[1].0 as usize,
                    );
                    to[s][cnt[s]] = ns2 as u32;
                    lab[s][cnt[s]] = 3; // both robots complete a cycle
                    cnt[s] += 1;
                }
                if ssync {
                    for i in 0..2 {
                        let di = dest(i);
                        if di == p[1 - i] {
                            continue; // gathered
                        }
                        let mut nc = [c0, c1];
                        nc[i] = act[i].0 as usize;
                        let (q0, q1) = if i == 0 { (di, p[1]) } else { (p[0], di) };
                        let ns2 = enc(if q0 < q1 { 0 } else { 1 }, nc[0], nc[1]);
                        to[s][cnt[s]] = ns2 as u32;
                        lab[s][cnt[s]] = 1 << i;
                        cnt[s] += 1;
                    }
                }
            }
        }
    }
    // Tarjan over a graph this small: plain recursion-free scan is fine.
    tiny_fair_scc(ns, &to, &lab, &cnt)
}

fn tiny_fair_scc(n: usize, to: &[[u32; 3]], lab: &[[u8; 3]], cnt: &[usize]) -> bool {
    let mut index = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on = vec![false; n];
    let mut comp = vec![u32::MAX; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut work: Vec<(u32, usize)> = Vec::new();
    let mut ctr = 0u32;
    let mut ncomp = 0u32;
    for s in 0..n {
        if index[s] != u32::MAX {
            continue;
        }
        index[s] = ctr;
        low[s] = ctr;
        ctr += 1;
        stack.push(s as u32);
        on[s] = true;
        work.push((s as u32, 0));
        while let Some(&(v, ei)) = work.last() {
            let vu = v as usize;
            let mut recursed = false;
            let mut e = ei;
            while e < cnt[vu] {
                let w = to[vu][e] as usize;
                if index[w] == u32::MAX {
                    *work.last_mut().unwrap() = (v, e + 1);
                    index[w] = ctr;
                    low[w] = ctr;
                    ctr += 1;
                    stack.push(w as u32);
                    on[w] = true;
                    work.push((w as u32, 0));
                    recursed = true;
                    break;
                } else if on[w] && index[w] < low[vu] {
                    low[vu] = index[w];
                }
                e += 1;
            }
            if recursed {
                continue;
            }
            *work.last_mut().unwrap() = (v, cnt[vu]);
            if low[vu] == index[vu] {
                let mut members = Vec::new();
                loop {
                    let w = stack.pop().unwrap();
                    on[w as usize] = false;
                    comp[w as usize] = ncomp;
                    members.push(w);
                    if w == v {
                        break;
                    }
                }
                let mut labs = 0u8;
                for &m in members.iter() {
                    let mu = m as usize;
                    for e in 0..cnt[mu] {
                        if comp[to[mu][e] as usize] == ncomp {
                            labs |= lab[mu][e];
                        }
                    }
                }
                ncomp += 1;
                if labs & 3 == 3 {
                    return true;
                }
            }
            work.pop();
            if let Some(&(p, _)) = work.last() {
                if low[vu] < low[p as usize] {
                    low[p as usize] = low[vu];
                }
            }
        }
    }
    false
}

// ------------------------------------------------------------------ pipeline

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stage {
    Fsync,
    Ssync,
    Async(Samples, usize),
}

struct Pipeline {
    light: Light,
    maxc: i128,
    stages: Vec<Stage>,
}

/// Runs the stages cheapest first and stops at the first `NO`.
/// Returns `(verdict, index of the stage that decided it)`.
fn run_pipeline(p: &Pipeline, ex: &mut Explorer, a: &Algo) -> (Verdict, usize) {
    let mut worst = Verdict::NoneFound;
    for (k, st) in p.stages.iter().enumerate() {
        let v = match *st {
            Stage::Fsync => {
                if sync_graph(a, false) {
                    Verdict::No
                } else {
                    Verdict::NoneFound
                }
            }
            Stage::Ssync => {
                if sync_graph(a, true) {
                    Verdict::No
                } else {
                    Verdict::NoneFound
                }
            }
            Stage::Async(s, limit) => ex.async_stage(a, p.light, s.set(), limit, p.maxc),
        };
        match v {
            Verdict::No => return (Verdict::No, k),
            Verdict::Unknown => worst = Verdict::Unknown,
            Verdict::NoneFound => {}
        }
    }
    (worst, p.stages.len())
}

// ----------------------------------------------------------------------- CLI

#[derive(Parser, Debug)]
#[clap(author, version,
       about = "Under-approximating (dual) checker: a NO is a proof of failure",
       long_about = None)]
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

    /// State budget of the first asynchronous stage
    #[clap(long, default_value = "4000")]
    limit1: usize,

    /// State budget of the second asynchronous stage
    #[clap(long, default_value = "60000")]
    limit2: usize,

    /// Flight sampling of the first asynchronous stage
    #[clap(long, value_enum, default_value = "none")]
    samples1: Samples,

    /// Flight sampling of the second asynchronous stage
    #[clap(long, value_enum, default_value = "seven")]
    samples2: Samples,

    /// Skip the second asynchronous stage
    #[clap(long)]
    one_async: bool,

    /// Skip the exact FSYNC and SSYNC stages (for cross-checking the
    /// asynchronous engine on its own; they are only a cheap pre-filter)
    #[clap(long)]
    no_sync: bool,

    /// Largest integer coordinate allowed, in bits (an edge whose normalised
    /// coordinates exceed it is dropped and the run marked truncated)
    #[clap(long, default_value = "59")]
    max_coord_bits: u32,

    #[clap(subcommand)]
    command: Command,
}

#[derive(Subcommand, Debug)]
enum Command {
    /// Check a single algorithm given by its code string, stage by stage
    Verify {
        /// Algorithm code string
        algorithm: String,
    },
    /// Check every algorithm of the model and report the ones not refuted
    Search {
        /// Number of worker threads
        #[clap(short = 'j', long)]
        threads: Option<usize>,
        /// Disable the colour-permutation symmetry reduction
        #[clap(long)]
        all: bool,
        /// Write the codes of the algorithms NOT refuted to this file
        #[clap(long)]
        out: Option<String>,
        /// Read code strings (one per line, or `SOLUTION <code>` lines) and
        /// check only those
        #[clap(long)]
        list: Option<String>,
    },
}

fn main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    let n = cli.n_colors;
    if n == 0 || n as usize > MAXCOLORS {
        anyhow::bail!("number of colors must be between 1 and {}", MAXCOLORS);
    }
    let mut stages = Vec::new();
    if !cli.no_sync {
        stages.push(Stage::Fsync);
        stages.push(Stage::Ssync);
    }
    stages.push(Stage::Async(cli.samples1, cli.limit1));
    if !cli.one_async {
        stages.push(Stage::Async(cli.samples2, cli.limit2));
    }
    let p = Pipeline {
        light: cli.light,
        maxc: 1i128 << cli.max_coord_bits,
        stages,
    };
    let biggest = p
        .stages
        .iter()
        .map(|s| match s {
            Stage::Async(_, l) => *l,
            _ => 0,
        })
        .max()
        .unwrap_or(16);

    let (kind, class_l, light, maxbits) = (cli.category, cli.class_L, cli.light, cli.max_coord_bits);
    match cli.command {
        Command::Verify { algorithm } => {
            let a = Algo::parse(kind, n, class_l, &algorithm)?;
            let mut ex = Explorer::new(biggest);
            println!("algorithm : {}", a.code());
            println!("lights    : {:?}", light);
            for st in p.stages.iter() {
                let (name, v) = match *st {
                    Stage::Fsync => (
                        "FSYNC (exact)".to_string(),
                        if sync_graph(&a, false) { Verdict::No } else { Verdict::NoneFound },
                    ),
                    Stage::Ssync => (
                        "SSYNC (exact)".to_string(),
                        if sync_graph(&a, true) { Verdict::No } else { Verdict::NoneFound },
                    ),
                    Stage::Async(s, limit) => {
                        let v = ex.async_stage(&a, p.light, s.set(), limit, p.maxc);
                        (
                            format!("ASYNC flight={:?} limit={}", s, limit),
                            v,
                        )
                    }
                };
                let states = match *st {
                    Stage::Async(..) => format!("  ({} states)", ex.states.len()),
                    _ => String::new(),
                };
                println!(
                    "{:<34}: {}{}",
                    name,
                    match v {
                        Verdict::No => "LIVELOCK  (sound NO)",
                        Verdict::Unknown => "no cycle found, TRUNCATED",
                        Verdict::NoneFound => "no cycle found, exhausted",
                    },
                    states
                );
                if v == Verdict::No {
                    println!("\nverdict   : NO — this algorithm provably does not solve rendezvous");
                    return Ok(());
                }
            }
            println!("\nverdict   : UNKNOWN — this checker cannot refute it.");
            println!("            That is NOT a claim that it works.");
        }
        Command::Search { threads, all, out, list } => {
            let threads = threads.unwrap_or_else(num_cpus::get);
            search(kind, n, class_l, light, maxbits, &p, biggest, threads, all, out, list)?;
        }
    }
    Ok(())
}

fn read_list(path: &str, kind: ModelKind, n: u32, class_l: bool) -> anyhow::Result<Vec<Algo>> {
    let txt = std::fs::read_to_string(path)?;
    let mut v = Vec::new();
    for line in txt.lines() {
        let line = line.trim();
        let code = line.strip_prefix("SOLUTION ").unwrap_or(line).trim();
        // tolerate trailing annotations such as the `truncated` / `exhausted`
        // tag this binary writes with --out
        let code = code.split_whitespace().next().unwrap_or("");
        if code.is_empty() || code.starts_with('#') {
            continue;
        }
        v.push(Algo::parse(kind, n, class_l, code)?);
    }
    Ok(v)
}

#[allow(clippy::too_many_arguments)]
fn search(
    kind: ModelKind,
    n: u32,
    class_l: bool,
    light: Light,
    maxbits: u32,
    p: &Pipeline,
    biggest: usize,
    nthreads: usize,
    all: bool,
    out: Option<String>,
    list: Option<String>,
) -> anyhow::Result<()> {
    let nrules = Algo::nrules(kind, n, class_l);
    let nact = (3 * n) as u64;
    let space = nact.pow(nrules as u32);

    let explicit = match &list {
        Some(path) => Some(read_list(path, kind, n, class_l)?),
        None => None,
    };
    let total = match &explicit {
        Some(v) => v.len() as u64,
        None => space,
    };

    eprintln!(
        "model {:?} {} colors{} | lights {:?} | {} guards | {} algorithms | {} threads",
        kind,
        n,
        if class_l { " class L" } else { "" },
        light,
        nrules,
        total,
        nthreads
    );
    eprintln!("stages: {:?}", p.stages);
    eprintln!("coordinate budget: 2^{}", maxbits);

    let (perms, inv) = permutations(n);
    let counter = AtomicU64::new(0);
    let done = AtomicU64::new(0);
    let n_considered = AtomicU64::new(0);
    let n_by_stage: Vec<AtomicU64> = (0..p.stages.len()).map(|_| AtomicU64::new(0)).collect();
    let n_unknown = AtomicU64::new(0);
    let n_nonefound = AtomicU64::new(0);
    let survivors: Mutex<Vec<(String, bool)>> = Mutex::new(Vec::new());
    const CHUNK: u64 = 1 << 14;
    let t0 = std::time::Instant::now();

    thread::scope(|sc| {
        for _ in 0..nthreads {
            sc.spawn(|| {
                let mut ex = Explorer::new(biggest);
                let mut digits = vec![0u32; nrules];
                loop {
                    let start = counter.fetch_add(CHUNK, Ordering::Relaxed);
                    if start >= total {
                        break;
                    }
                    let end = (start + CHUNK).min(total);
                    let mut lc = 0u64;
                    let mut lstage = vec![0u64; p.stages.len()];
                    let (mut lunk, mut lnone) = (0u64, 0u64);
                    let mut local: Vec<(String, bool)> = Vec::new();
                    for pos in start..end {
                        let a = match &explicit {
                            Some(v) => v[pos as usize],
                            None => {
                                let mut v = pos;
                                for d in digits.iter_mut() {
                                    *d = (v % nact) as u32;
                                    v /= nact;
                                }
                                Algo::from_digits(kind, n, class_l, &digits)
                            }
                        };
                        if !all && explicit.is_none() && !a.is_canonical(&perms, &inv) {
                            continue;
                        }
                        lc += 1;
                        let (v, k) = run_pipeline(p, &mut ex, &a);
                        match v {
                            Verdict::No => lstage[k] += 1,
                            Verdict::Unknown => {
                                lunk += 1;
                                local.push((a.code(), true));
                            }
                            Verdict::NoneFound => {
                                lnone += 1;
                                local.push((a.code(), false));
                            }
                        }
                    }
                    n_considered.fetch_add(lc, Ordering::Relaxed);
                    for (i, x) in lstage.iter().enumerate() {
                        n_by_stage[i].fetch_add(*x, Ordering::Relaxed);
                    }
                    n_unknown.fetch_add(lunk, Ordering::Relaxed);
                    n_nonefound.fetch_add(lnone, Ordering::Relaxed);
                    if !local.is_empty() {
                        survivors.lock().unwrap().extend(local);
                    }
                    let prev = done.fetch_add(end - start, Ordering::Relaxed);
                    let d = prev + (end - start);
                    if prev >> 23 != d >> 23 {
                        eprintln!(
                            "  {:>5.1}%  considered={} refuted={} not-refuted={}  [{:.0}s]",
                            100.0 * d as f64 / total as f64,
                            n_considered.load(Ordering::Relaxed),
                            n_by_stage.iter().map(|x| x.load(Ordering::Relaxed)).sum::<u64>(),
                            n_unknown.load(Ordering::Relaxed)
                                + n_nonefound.load(Ordering::Relaxed),
                            t0.elapsed().as_secs_f64()
                        );
                    }
                }
            });
        }
    });

    let elapsed = t0.elapsed();
    let considered = n_considered.load(Ordering::Relaxed);
    println!("algorithms considered : {}", considered);
    for (i, st) in p.stages.iter().enumerate() {
        println!(
            "refuted by {:<22}: {}",
            match st {
                Stage::Fsync => "FSYNC (exact)".to_string(),
                Stage::Ssync => "SSYNC (exact)".to_string(),
                Stage::Async(s, l) => format!("ASYNC {:?}/{}", s, l),
            },
            n_by_stage[i].load(Ordering::Relaxed)
        );
    }
    let unk = n_unknown.load(Ordering::Relaxed);
    let none = n_nonefound.load(Ordering::Relaxed);
    println!("NOT refuted (truncated)  : {}", unk);
    println!("NOT refuted (exhausted)  : {}", none);
    println!("NOT refuted, total       : {}", unk + none);
    println!(
        "wall time                : {:.2} s on {} threads",
        elapsed.as_secs_f64(),
        nthreads
    );
    println!(
        "throughput               : {:.3} us wall / algorithm considered ({:.3} thread-us)",
        elapsed.as_secs_f64() * 1e6 / considered.max(1) as f64,
        elapsed.as_secs_f64() * 1e6 * nthreads as f64 / considered.max(1) as f64
    );
    let mut f = survivors.lock().unwrap().clone();
    f.sort();
    if let Some(path) = out {
        let mut fh = std::fs::File::create(&path)?;
        for (c, trunc) in f.iter() {
            writeln!(fh, "{} {}", c, if *trunc { "truncated" } else { "exhausted" })?;
        }
        eprintln!("{} not-refuted codes written to {}", f.len(), path);
    } else {
        for (c, trunc) in f.iter().take(1000) {
            println!("NOTREFUTED {} {}", c, if *trunc { "truncated" } else { "exhausted" });
        }
        if f.len() > 1000 {
            println!("... and {} more (use --out)", f.len() - 1000);
        }
    }
    Ok(())
}

// --------------------------------------------------------------------- tests

#[cfg(test)]
mod tests {
    use super::*;

    fn pipe(light: Light, samples: Samples, limit: usize) -> Pipeline {
        Pipeline {
            light,
            maxc: 1i128 << 59,
            stages: vec![Stage::Fsync, Stage::Ssync, Stage::Async(samples, limit)],
        }
    }

    fn verdict(code: &str, n: u32, class_l: bool, light: Light) -> Verdict {
        let a = Algo::parse(ModelKind::Full, n, class_l, code).unwrap();
        let p = pipe(light, Samples::Seven, 60000);
        let mut ex = Explorer::new(60000);
        run_pipeline(&p, &mut ex, &a).0
    }

    /// A two-colour algorithm certified under atomic lights must never be
    /// refuted by the dual checker under atomic lights.
    #[test]
    fn atomic_two_colour_winner_is_not_refuted() {
        let code = "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_S0_H1_O0_S1_S0";
        assert_ne!(verdict(code, 2, false, Light::Atomic), Verdict::No);
    }

    /// The same algorithm under regular lights must be refuted (the two-colour
    /// regular impossibility of `paper/two-colour-impossibility.tex`).
    #[test]
    fn same_algorithm_is_refuted_under_regular_lights() {
        let code = "00s_01s_10s_11s_00d_01d_10d_11d__S0_S0_O1_S0_H1_O0_S1_S0";
        assert_eq!(verdict(code, 2, false, Light::Regular), Verdict::No);
    }

    /// A three-colour class-L algorithm certified under regular lights must
    /// never be refuted. This one is `src/promela/Regular3.pml`.
    #[test]
    fn three_colour_winner_is_not_refuted() {
        let code = "00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0";
        assert_ne!(verdict(code, 3, true, Light::Regular), Verdict::No);
    }

    /// Normalisation is the affine quotient: scaling and translating a
    /// configuration must not change its canonical form.
    #[test]
    fn normalisation_is_affine_invariant() {
        let mut a = [0i128, 3, 7, 7];
        let mut b = [10i128, 19, 31, 31]; // 10 + 3x
        assert!(normalise(&mut a, 1 << 59));
        assert!(normalise(&mut b, 1 << 59));
        assert_eq!(a, b);
    }

    /// `gathered` is generous to the algorithm: co-located but with a pending
    /// move elsewhere is not gathered.
    #[test]
    fn transient_colocation_is_not_gathered() {
        let c = Conf {
            pos: [1, 1],
            dest: [1, 3],
            col: [0, 0],
            ncol: [0, 0],
            ph: [P_LOOK, P_BM],
        };
        assert!(!c.gathered());
        let d = Conf { dest: [1, 1], ..c };
        assert!(d.gathered());
    }
}
