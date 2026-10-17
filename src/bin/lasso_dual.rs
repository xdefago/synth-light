//! `lasso_dual` — an UNDER-approximating ("sound NO") checker, the dual of
//! `fast_check`.
//!
//! ```text
//!     fast_check  says PASS      =>  the algorithm provably solves rendezvous
//!     fast_check  says fail      =>  nothing follows
//!
//!     lasso_dual  says NO        =>  the algorithm provably does NOT solve rendezvous
//!     lasso_dual  says UNKNOWN   =>  NOTHING follows.  Never read it as "it works".
//! ```
//!
//! Running both sorts every algorithm into YES / NO / UNDECIDED.  YES and NO
//! must be disjoint.
//!
//! # The model
//!
//! A transcription of `proof/flight_model.py` = Section 2 of
//! `paper/two-colour-impossibility.tex`, generalised from 2 to n colours.
//! Positions are exact rationals; five events per cycle (Look, BeginWrite,
//! EndWrite, BeginMove, EndMove), `phase` naming the *next* event; a Look inside
//! the other's write window may read either colour (regular lights); a Look
//! while the other is in flight may find it at a sampled point of the segment.
//! There is no MISS and no SAME/NEAR/FAR abstraction: those are
//! over-approximations and would destroy the soundness of a NO.
//!
//! Under rigid motion `land == pos` at every phase but EndMove, and `land ==
//! dest` there, while `dest == pos` at Look; so the six coordinates of the
//! paper's configuration are carried here as four, `(pos, tgt)` per robot with
//! `tgt = dest` (phases BW/EW/BM), `tgt = land` (phase EM), `tgt = pos` (phase
//! Look).  That is a bijection, not an abstraction.
//!
//! # Why a NO is a real NO — lemmas L1, L2, L3 of Section 3 of that paper
//!
//! * **L1 (affine equivariance).** Under rigid motion the transition relation
//!   commutes with `z -> alpha z + beta`, `alpha != 0`, and `gathered` is
//!   preserved both ways.  States are therefore stored modulo that group: the
//!   four coordinates are translated so the minimum is 0, divided by their gcd,
//!   and reflected (`x -> max - x`, i.e. `alpha < 0`) when that is
//!   lexicographically smaller.  Equal keys are affine images of one another.
//! * **L2 (loop iteration).** A cycle in that quotient is a finite legal
//!   execution from `c` to `phi(c)`; with no gathered configuration on it and
//!   each robot completing a cycle, it pumps to a fair gather-free infinite
//!   execution.  Fairness is enforced *structurally*, see `Search` below.
//! * **L3 (apart-independence).** With `--no-colocated` no Look ever observes
//!   the other robot at the looker's own position, so the co-located rules are
//!   never consulted and one hit refutes every filling of them.
//!
//! Everything this binary *restricts* only removes adversary power and so keeps
//! a NO sound: rigid motion, the finitely many sampled points of a flight
//! segment, the state budget, the coordinate cap, the cap on consecutive events
//! by one robot, and (optionally) forbidding co-located Looks.  Exhausting any
//! budget reports UNKNOWN, never NO.
//!
//! # Order of work, cheapest first
//!
//! 1. **exact FSYNC** — a fully synchronous execution is a legal asynchronous
//!    one and no Look in it overlaps a write window, so an *exact* FSYNC
//!    livelock is a real livelock under atomic, regular and safe lights alike.
//!    Deterministic map on n^2 colour pairs; a repeat is a livelock.
//! 2. **exact SSYNC** — same argument; n^2 nodes, three rounds each.
//! 3. **ASYNC lasso search** — depth-first search in the quotient of the full
//!    model, stopping at the first back edge.
//!
//! # Fairness, structurally
//!
//! A robot's phase advances one step of a 5-cycle per event, so on a closed
//! walk a robot that acts at all acts a multiple of 5 times and performs an
//! EndMove.  A cycle is therefore fair iff **both** robots act on it.  The
//! ASYNC search puts `(last actor, length of its current run)` into the state
//! and caps the run at `--maxrun`: on a cycle the run length of a lone actor
//! would have to increase forever, so *every* cycle of that product has both
//! robots acting and is fair.  No cycle has to be rejected after the fact, and
//! the first back edge found is the answer.  The optional second pass
//! (`--nested`) drops the cap and uses the classical nested DFS over the
//! Büchi product instead.
//!
//! # Self-audit
//!
//! Every NO is re-derived: the event list is replayed by `audit`, an
//! independent exact-rational (i128) implementation that shares no code with
//! the search, checking enabledness, legality of every observation, absence of
//! a gathered configuration, closure of the loop up to an affine map, and one
//! EndMove per robot on the loop.  `--cert` writes the same witnesses out in
//! the schema of `proof/certificate.json`, so `proof/check_certificate.py` —
//! written before this binary and not modified — can validate them too.

use std::io::Write as _;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use clap::{Parser, Subcommand, ValueEnum};

use synth_lights::algorithm::{Action, Algorithm, Guard};
use synth_lights::common::{Color, Distance, Move};

// --------------------------------------------------------------------- algos

const M_STAY: u32 = 0;
const M_HALF: u32 = 1;
const M_OTHER: u32 = 2;

const MAXRULES: usize = 128;

#[derive(Clone, Copy, PartialEq, Eq, Debug, ValueEnum)]
pub enum Light {
    Atomic,
    Regular,
    Safe,
}

/// An algorithm of the `Full` model: a table indexed by (same position?, my
/// colour, colour seen).  Layout and enumeration order are those of
/// `fast_check`, so code strings and indices agree.
#[derive(Clone, Copy)]
struct Algo {
    n: u32,
    class_l: bool,
    nc: [u8; MAXRULES],
    mv: [u8; MAXRULES],
}

impl Algo {
    fn new(n: u32, class_l: bool) -> Self {
        Algo { n, class_l, nc: [0; MAXRULES], mv: [0; MAXRULES] }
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
    fn idx(&self, same: bool, me: u32, other: u32) -> usize {
        let base = (self.n * self.n) as usize;
        let off = (me * self.n + other) as usize;
        if self.class_l {
            off
        } else if same {
            off
        } else {
            base + off
        }
    }

    #[inline(always)]
    fn get(&self, same: bool, me: u32, other: u32) -> (u32, u32) {
        let i = self.idx(same, me, other);
        (self.nc[i] as u32, self.mv[i] as u32)
    }

    fn from_digits(n: u32, class_l: bool, digits: &[u32]) -> Self {
        let mut a = Algo::new(n, class_l);
        for (i, d) in digits.iter().enumerate() {
            a.nc[i] = (d % n) as u8;
            a.mv[i] = (d / n) as u8;
        }
        a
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
            for me in 0..self.n {
                for ot in 0..self.n {
                    guards.push(if self.class_l {
                        Guard::LFull(Color(me as u8), Color(ot as u8))
                    } else {
                        Guard::Full(Color(me as u8), Color(ot as u8), d)
                    });
                    let i = self.idx(sp, me, ot);
                    let mv = match self.mv[i] as u32 {
                        M_STAY => Move::Stay,
                        M_HALF => Move::ToHalf,
                        _ => Move::ToOther,
                    };
                    actions.push(Action(Color(self.nc[i]), mv));
                }
            }
        }
        Algorithm::new(self.n as u8, &guards, &actions)
    }

    fn code(self) -> String {
        self.to_algorithm().as_code()
    }

    /// digit of guard `i` after renaming colours by `p` (inverse `pinv`)
    #[inline(always)]
    fn permuted_digit(&self, i: usize, p: &[u32], pinv: &[u32]) -> u32 {
        let n = self.n;
        let base = (n * n) as usize;
        let sp = self.class_l || i < base;
        let off = i % base;
        let (me, ot) = ((off / n as usize) as u32, (off % n as usize) as u32);
        let (onc, omv) = self.get(sp, pinv[me as usize], pinv[ot as usize]);
        omv * n + p[onc as usize]
    }

    #[inline(always)]
    fn digit(&self, i: usize) -> u32 {
        self.mv[i] as u32 * self.n + self.nc[i] as u32
    }

    /// lexicographically smallest of its colour-permutation class?
    fn is_canonical(&self, perms: &[Vec<u32>], inv: &[Vec<u32>]) -> bool {
        let nr = Algo::nrules(self.n, self.class_l);
        for (p, pinv) in perms.iter().zip(inv.iter()).skip(1) {
            for i in 0..nr {
                let sv = self.digit(i);
                let pv = self.permuted_digit(i, p, pinv);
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

    /// how many colour permutations fix this algorithm (orbit = n!/this)
    fn stabiliser(&self, perms: &[Vec<u32>], inv: &[Vec<u32>]) -> u32 {
        let nr = Algo::nrules(self.n, self.class_l);
        let mut k = 0;
        for (p, pinv) in perms.iter().zip(inv.iter()) {
            if (0..nr).all(|i| self.permuted_digit(i, p, pinv) == self.digit(i)) {
                k += 1;
            }
        }
        k
    }

    fn parse(n: u32, class_l: bool, code: &str) -> anyhow::Result<Algo> {
        let (gs, acts) = code
            .split_once("__")
            .ok_or_else(|| anyhow::anyhow!("missing '__' separator"))?;
        let gs: Vec<&str> = gs.split('_').collect();
        let acts: Vec<&str> = acts.split('_').collect();
        let expected = Algo::nrules(n, class_l);
        if gs.len() != expected || acts.len() != expected {
            anyhow::bail!("{} guards / {} actions, model expects {}", gs.len(), acts.len(), expected);
        }
        let mut a = Algo::new(n, class_l);
        for (g, act) in gs.iter().zip(acts.iter()) {
            let gb = g.as_bytes();
            let me = (gb[0] - b'0') as u32;
            let ot = (gb[1] - b'0') as u32;
            let same = if class_l { true } else { gb[2] == b's' };
            let ab = act.as_bytes();
            let mv = match ab[0] {
                b'S' => M_STAY,
                b'H' => M_HALF,
                b'O' => M_OTHER,
                _ => anyhow::bail!("bad move in {act}"),
            };
            let nc = (ab[1] - b'0') as u32;
            if me >= n || ot >= n || nc >= n {
                anyhow::bail!("colour out of range in {g}/{act}");
            }
            let i = a.idx(same, me, ot);
            a.nc[i] = nc as u8;
            a.mv[i] = mv as u8;
        }
        Ok(a)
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

// --------------------------------------------------------------------- model

const PH_L: u8 = 0;
const PH_BW: u8 = 1;
const PH_EW: u8 = 2;
const PH_BM: u8 = 3;
const PH_EM: u8 = 4;

/// where a Look may find a robot in flight: `pos + (k/m)(land - pos)`
const SAMPLES: [(i64, i64); 7] = [(0, 1), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (1, 1)];

/// coordinates are capped here; a branch leaving the cap is dropped (sound: it
/// only removes adversary power) and the run is flagged truncated
const LIMIT: i64 = 1 << 40;

/// A configuration modulo the affine group.  `x = [pos0, tgt0, pos1, tgt1]`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Cfg {
    x: [i64; 4],
    col: [u8; 2],
    ncol: [u8; 2],
    ph: [u8; 2],
}

#[inline]
fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// translate the minimum to 0, divide by the gcd, reflect if that is smaller.
/// Returns false when the result leaves the coordinate cap.
#[inline]
fn normalise(x: &mut [i64; 4]) -> bool {
    let mut mn = x[0];
    let mut mx = x[0];
    for k in 1..4 {
        if x[k] < mn {
            mn = x[k];
        }
        if x[k] > mx {
            mx = x[k];
        }
    }
    if mn != 0 {
        for v in x.iter_mut() {
            *v -= mn;
        }
        mx -= mn;
    }
    if mx == 0 {
        return true; // every coordinate coincides: gathered, never stored
    }
    let mut g = 0;
    for &v in x.iter() {
        g = gcd(g, v);
    }
    if g > 1 {
        for v in x.iter_mut() {
            *v /= g;
        }
        mx /= g;
    }
    if mx > LIMIT {
        return false;
    }
    let m = [mx - x[0], mx - x[1], mx - x[2], mx - x[3]];
    if m < *x {
        *x = m;
    }
    true
}

#[inline]
fn gathered(c: &Cfg) -> bool {
    c.x[0] == c.x[2]
        && (c.ph[0] == PH_L || c.x[1] == c.x[0])
        && (c.ph[1] == PH_L || c.x[3] == c.x[0])
}

/// one event: acting robot, and for a Look the colour read and the flight
/// sample index (255 when the event is not a Look)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Ev {
    r: u8,
    c: u8,
    t: u8,
}

const NOT_LOOK: u8 = 255;

struct Engine {
    a: Algo,
    light: Light,
    no_coloc: bool,
    nsamp: usize,
}

impl Engine {
    /// legal successors of advancing robot `i`; returns false if some successor
    /// had to be dropped for leaving the coordinate cap
    fn succs(&self, c: &Cfg, i: usize, out: &mut Vec<(Cfg, Ev)>) -> bool {
        let o = 1 - i;
        let mut complete = true;
        match c.ph[i] {
            PH_L => {
                let n = self.a.n;
                let in_flight = c.ph[o] == PH_EM && c.x[2 * o + 1] != c.x[2 * o];
                let ns = if in_flight { self.nsamp } else { 1 };
                let writing = c.ph[o] == PH_EW && c.ncol[o] != c.col[o];
                let (c_lo, c_hi, c_alt) = match self.light {
                    Light::Atomic => (c.col[o] as u32, c.col[o] as u32, None),
                    Light::Regular => {
                        if writing {
                            (c.col[o] as u32, c.col[o] as u32, Some(c.ncol[o] as u32))
                        } else {
                            (c.col[o] as u32, c.col[o] as u32, None)
                        }
                    }
                    Light::Safe => {
                        if writing {
                            (0, n - 1, None)
                        } else {
                            (c.col[o] as u32, c.col[o] as u32, None)
                        }
                    }
                };
                let mut gamma = c_lo;
                loop {
                    for si in 0..ns {
                        let (k, m) = SAMPLES[si];
                        // p = pm / m
                        let pm = (m - k) * c.x[2 * o] + k * c.x[2 * o + 1];
                        let same = pm == m * c.x[2 * i];
                        if self.no_coloc && same {
                            continue;
                        }
                        let (nc, mv) = self.a.get(same, c.col[i] as u32, gamma);
                        let s = if mv == M_HALF { 2 * m } else { m };
                        let mut d = *c;
                        for q in 0..4 {
                            d.x[q] = c.x[q] * s;
                        }
                        let ps = pm * (s / m);
                        d.x[2 * i + 1] = match mv {
                            M_STAY => d.x[2 * i],
                            M_HALF => (d.x[2 * i] + ps) / 2,
                            _ => ps,
                        };
                        d.ncol[i] = nc as u8;
                        d.ph[i] = PH_BW;
                        if !normalise(&mut d.x) {
                            complete = false;
                            continue;
                        }
                        if gathered(&d) {
                            continue; // rendezvous: the adversary does not take it
                        }
                        out.push((d, Ev { r: i as u8, c: gamma as u8, t: si as u8 }));
                    }
                    if let Some(alt) = c_alt {
                        if gamma == c_lo && alt != c_lo {
                            gamma = alt;
                            continue;
                        }
                        break;
                    }
                    if gamma >= c_hi {
                        break;
                    }
                    gamma += 1;
                }
            }
            PH_BW => {
                let mut d = *c;
                d.ph[i] = PH_EW;
                if !gathered(&d) {
                    out.push((d, Ev { r: i as u8, c: 0, t: NOT_LOOK }));
                }
            }
            PH_EW => {
                let mut d = *c;
                d.col[i] = d.ncol[i];
                d.ph[i] = PH_BM;
                if !gathered(&d) {
                    out.push((d, Ev { r: i as u8, c: 0, t: NOT_LOOK }));
                }
            }
            PH_BM => {
                // rigid motion: land = dest, already carried in tgt
                let mut d = *c;
                d.ph[i] = PH_EM;
                if !gathered(&d) {
                    out.push((d, Ev { r: i as u8, c: 0, t: NOT_LOOK }));
                }
            }
            _ => {
                let mut d = *c;
                d.x[2 * i] = d.x[2 * i + 1];
                d.ph[i] = PH_L;
                normalise(&mut d.x); // cannot grow
                if !gathered(&d) {
                    out.push((d, Ev { r: i as u8, c: 0, t: NOT_LOOK }));
                }
            }
        }
        complete
    }
}

fn start_cfg(c0: u8, c1: u8) -> Cfg {
    Cfg { x: [0, 0, 1, 1], col: [c0, c1], ncol: [c0, c1], ph: [PH_L, PH_L] }
}

// ------------------------------------------------------------------- witness

#[derive(Clone)]
struct Witness {
    c0: [u8; 2],
    prefix: Vec<Ev>,
    lasso: Vec<Ev>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    /// a real livelock was exhibited
    No,
    /// nothing follows
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stage {
    Fsync,
    Ssync,
    Async,
    Graph,
    None,
}

// ============================================================== exact FSYNC
//
// A fully synchronous round is the legal asynchronous schedule
//     Look0 Look1 BW0 BW1 EW0 EW1 BM0 BM1 EM0 EM1
// Look1 happens while robot 0 is at BeginWrite, not inside its write window, so
// both Looks read truthfully and the round is legal under atomic, regular and
// safe lights alike.  Positions change only at the two EndMoves, so with the
// robots normalised to 0 and 1 the round reaches a gathered configuration
// exactly when the two destinations coincide.  Every other round leaves the
// robots apart and idle, i.e. at an affine image of the start, so the whole
// FSYNC behaviour is the deterministic map below on colour pairs.  Both robots
// perform an EndMove per round, so any cycle of it is fair.

/// destinations coincide, i.e. this round gathers
#[inline]
fn fsync_gathers(m0: u32, m1: u32) -> bool {
    (m0 == M_HALF && m1 == M_HALF) || (m0 == M_OTHER && m1 == M_STAY) || (m0 == M_STAY && m1 == M_OTHER)
}

fn fsync_round_events(c0: u8, c1: u8) -> [Ev; 10] {
    [
        Ev { r: 0, c: c1, t: 0 },
        Ev { r: 1, c: c0, t: 0 },
        Ev { r: 0, c: 0, t: NOT_LOOK },
        Ev { r: 1, c: 0, t: NOT_LOOK },
        Ev { r: 0, c: 0, t: NOT_LOOK },
        Ev { r: 1, c: 0, t: NOT_LOOK },
        Ev { r: 0, c: 0, t: NOT_LOOK },
        Ev { r: 1, c: 0, t: NOT_LOOK },
        Ev { r: 0, c: 0, t: NOT_LOOK },
        Ev { r: 1, c: 0, t: NOT_LOOK },
    ]
}

fn ssync_round_events(i: u8, seen: u8) -> [Ev; 5] {
    [
        Ev { r: i, c: seen, t: 0 },
        Ev { r: i, c: 0, t: NOT_LOOK },
        Ev { r: i, c: 0, t: NOT_LOOK },
        Ev { r: i, c: 0, t: NOT_LOOK },
        Ev { r: i, c: 0, t: NOT_LOOK },
    ]
}

/// Exact FSYNC livelock: iterate the deterministic round map from every initial
/// colour pair; a repeat without gathering is a fair gather-free execution.
fn fsync_livelock(a: &Algo) -> Option<Witness> {
    let n = a.n;
    for s0 in 0..n {
        for s1 in 0..n {
            let mut seen = vec![usize::MAX; (n * n) as usize];
            let (mut c0, mut c1) = (s0, s1);
            let mut hist: Vec<(u32, u32)> = Vec::new();
            loop {
                let key = (c0 * n + c1) as usize;
                if seen[key] != usize::MAX {
                    let head = seen[key];
                    let mut pre = Vec::new();
                    for &(a0, a1) in &hist[..head] {
                        pre.extend_from_slice(&fsync_round_events(a0 as u8, a1 as u8));
                    }
                    let mut lp = Vec::new();
                    for &(a0, a1) in &hist[head..] {
                        lp.extend_from_slice(&fsync_round_events(a0 as u8, a1 as u8));
                    }
                    return Some(Witness { c0: [s0 as u8, s1 as u8], prefix: pre, lasso: lp });
                }
                seen[key] = hist.len();
                let (nc0, m0) = a.get(false, c0, c1);
                let (nc1, m1) = a.get(false, c1, c0);
                if fsync_gathers(m0, m1) {
                    break;
                }
                hist.push((c0, c1));
                c0 = nc0;
                c1 = nc1;
            }
        }
    }
    None
}

// ============================================================== exact SSYNC
//
// Same argument, with rounds that activate one robot or both.  A lone robot's
// round gathers exactly when it moves onto the other, i.e. ToOther.  The state
// is again the colour pair; the product with the two-bit record of which robots
// have completed a cycle since the last reset makes every cycle through an
// accepting node fair.

/// SSYNC round: Some((new colours, EndMove mask)) or None when it gathers
#[inline]
fn ssync_round(a: &Algo, c0: u32, c1: u32, kind: u8) -> Option<(u32, u32, u8)> {
    match kind {
        0 => {
            let (nc, mv) = a.get(false, c0, c1);
            if mv == M_OTHER {
                None
            } else {
                Some((nc, c1, 0b01))
            }
        }
        1 => {
            let (nc, mv) = a.get(false, c1, c0);
            if mv == M_OTHER {
                None
            } else {
                Some((c0, nc, 0b10))
            }
        }
        _ => {
            let (nc0, m0) = a.get(false, c0, c1);
            let (nc1, m1) = a.get(false, c1, c0);
            if fsync_gathers(m0, m1) {
                None
            } else {
                Some((nc0, nc1, 0b11))
            }
        }
    }
}

/// Exact SSYNC livelock, by reachability in the (colour pair x fairness)
/// product.  `f` records which robots have completed a cycle; `f == 3` is
/// accepting and resets on departure, so a cycle through an accepting node has
/// both robots completing a cycle and is fair.
fn ssync_livelock(a: &Algo) -> Option<Witness> {
    let n = a.n as usize;
    let nn = n * n;
    let nv = nn * 4;
    let id = |c0: usize, c1: usize, f: usize| (c0 * n + c1) * 4 + f;
    // successors
    let step = |v: usize, k: u8| -> Option<usize> {
        let f = v % 4;
        let c0 = (v / 4) / n;
        let c1 = (v / 4) % n;
        let (d0, d1, em) = ssync_round(a, c0 as u32, c1 as u32, k)?;
        let base = if f == 3 { 0 } else { f };
        Some(id(d0 as usize, d1 as usize, base | em as usize))
    };
    // reachable from the initial nodes (every colour pair, f = 0)
    let mut reach = vec![false; nv];
    let mut par = vec![(usize::MAX, 0u8); nv];
    let mut q = Vec::new();
    for c0 in 0..n {
        for c1 in 0..n {
            let v = id(c0, c1, 0);
            if !reach[v] {
                reach[v] = true;
                q.push(v);
            }
        }
    }
    let mut qi = 0;
    while qi < q.len() {
        let v = q[qi];
        qi += 1;
        for k in 0..3u8 {
            if let Some(w) = step(v, k) {
                if !reach[w] {
                    reach[w] = true;
                    par[w] = (v, k);
                    q.push(w);
                }
            }
        }
    }
    // an accepting node that reaches itself
    for seed in 0..nv {
        if !reach[seed] || seed % 4 != 3 {
            continue;
        }
        let mut back = vec![(usize::MAX, 0u8); nv];
        let mut seen2 = vec![false; nv];
        let mut q2 = Vec::new();
        for k in 0..3u8 {
            if let Some(w) = step(seed, k) {
                if w == seed {
                    back[seed] = (seed, k);
                    q2.clear();
                    break;
                }
                if !seen2[w] {
                    seen2[w] = true;
                    back[w] = (seed, k);
                    q2.push(w);
                }
            }
        }
        let mut found = back[seed].0 != usize::MAX;
        let mut qi2 = 0;
        while !found && qi2 < q2.len() {
            let v = q2[qi2];
            qi2 += 1;
            for k in 0..3u8 {
                if let Some(w) = step(v, k) {
                    if w == seed {
                        back[seed] = (v, k);
                        found = true;
                        break;
                    }
                    if !seen2[w] {
                        seen2[w] = true;
                        back[w] = (v, k);
                        q2.push(w);
                    }
                }
            }
        }
        if !found {
            continue;
        }
        // walk the two paths back
        let path = |mut v: usize, pred: &Vec<(usize, u8)>, stop_at_start: bool| -> Vec<(usize, u8)> {
            let mut out = Vec::new();
            loop {
                let (p, k) = pred[v];
                if p == usize::MAX {
                    break;
                }
                out.push((p, k));
                if stop_at_start && p == seed {
                    break;
                }
                v = p;
                if out.len() > 4096 {
                    break;
                }
            }
            out.reverse();
            out
        };
        let lp = path(seed, &back, true);
        let pre = path(seed, &par, false);
        // events
        let ev_of = |v: usize, k: u8| -> Vec<Ev> {
            let c0 = ((v / 4) / n) as u8;
            let c1 = ((v / 4) % n) as u8;
            match k {
                0 => ssync_round_events(0, c1).to_vec(),
                1 => ssync_round_events(1, c0).to_vec(),
                _ => fsync_round_events(c0, c1).to_vec(),
            }
        };
        let root = if let Some(&(v, _)) = pre.first() { v } else { seed };
        let c0 = ((root / 4) / n) as u8;
        let c1 = ((root / 4) % n) as u8;
        let mut pe = Vec::new();
        for &(v, k) in &pre {
            pe.extend(ev_of(v, k));
        }
        let mut le = Vec::new();
        for &(v, k) in &lp {
            le.extend(ev_of(v, k));
        }
        if le.is_empty() {
            continue;
        }
        return Some(Witness { c0: [c0, c1], prefix: pe, lasso: le });
    }
    None
}


// ======================================================== the ASYNC searches

/// open-addressed state table, cleared in O(1) by bumping `gen`
struct Tab {
    key: Vec<Cfg>,
    aux: Vec<u8>,
    stamp: Vec<u32>,
    st: Vec<u8>,
    dep: Vec<u32>,
    mask: usize,
    gen: u32,
    live: usize,
}

#[inline]
fn hash_node(c: &Cfg, aux: u8) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &v in c.x.iter() {
        h = (h ^ v as u64).wrapping_mul(0x100_0000_01b3);
    }
    let d = c.col[0] as u64
        | (c.col[1] as u64) << 8
        | (c.ncol[0] as u64) << 16
        | (c.ncol[1] as u64) << 24
        | (c.ph[0] as u64) << 32
        | (c.ph[1] as u64) << 40
        | (aux as u64) << 48;
    h = (h ^ d).wrapping_mul(0x100_0000_01b3);
    h ^ (h >> 31)
}

impl Tab {
    fn with_capacity(n: usize) -> Tab {
        let cap = n.next_power_of_two().max(1024);
        Tab {
            key: vec![start_cfg(0, 0); cap],
            aux: vec![0; cap],
            stamp: vec![0; cap],
            st: vec![0; cap],
            dep: vec![0; cap],
            mask: cap - 1,
            gen: 1, // stamps start at 0: a fresh table is empty
            live: 0,
        }
    }

    fn clear(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            for s in self.stamp.iter_mut() {
                *s = 0;
            }
            self.gen = 1;
        }
        self.live = 0;
    }

    /// slot of (c, aux); `.1` is true when the slot was free (and is now taken).
    /// `None` when the table is at its load factor and the key is absent: the
    /// caller must then treat the state as unexplored (truncation), never as
    /// explored.  Keeping the load factor below 1 is also what makes the linear
    /// probe terminate.
    #[inline]
    fn slot(&mut self, c: &Cfg, aux: u8) -> Option<(usize, bool)> {
        let mut i = (hash_node(c, aux) as usize) & self.mask;
        loop {
            if self.stamp[i] != self.gen {
                if self.live * 4 >= self.mask * 3 {
                    return None;
                }
                self.stamp[i] = self.gen;
                self.key[i] = *c;
                self.aux[i] = aux;
                self.st[i] = 0;
                self.dep[i] = 0;
                self.live += 1;
                return Some((i, true));
            }
            if self.aux[i] == aux && self.key[i] == *c {
                return Some((i, false));
            }
            i = (i + 1) & self.mask;
        }
    }

}

#[derive(Default, Clone, Copy)]
struct Stats {
    states: u64,
    depth: u32,
    truncated: bool,
}

struct Frame {
    c: Cfg,
    aux: u8,
    ev: Ev,
    base: usize,
    next: usize,
    end: usize,
}

/// Stage A.  DFS over `configuration x (last actor, length of its run)`, the run
/// capped at `maxrun`.  On a cycle the run length of a lone actor could never
/// return to its own value, so every cycle of this product has both robots
/// acting and, by the 5-phase argument, both completing a cycle: it is fair.
/// The first back edge is therefore the answer, and a DFS that finds no back
/// edge has proved the explored product acyclic (within the budget).
fn async_lasso_capped(
    eng: &Engine,
    tab: &mut Tab,
    budget: usize,
    maxrun: u8,
    st: &mut Stats,
) -> Option<Witness> {
    tab.clear();
    let n = eng.a.n as u8;
    let mut arena: Vec<(Cfg, Ev)> = Vec::with_capacity(256);
    let mut stack: Vec<Frame> = Vec::with_capacity(256);
    let enc = |last: u8, run: u8| -> u8 { last * 32 + run };
    for r0 in 0..n {
        for r1 in 0..n {
            let root = start_cfg(r0, r1);
            let raux = enc(2, 0);
            let (s, fresh) = match tab.slot(&root, raux) {
                Some(x) => x,
                None => {
                    st.truncated = true;
                    continue;
                }
            };
            if !fresh {
                continue;
            }
            tab.st[s] = 1;
            tab.dep[s] = 0;
            arena.clear();
            stack.clear();
            let base = arena.len();
            gen_succs(eng, &root, raux, maxrun, &mut arena, st);
            stack.push(Frame { c: root, aux: raux, ev: Ev { r: 0, c: 0, t: NOT_LOOK }, base, next: base, end: arena.len() });
            while let Some(top) = stack.last_mut() {
                if top.next < top.end {
                    let (d, ev) = arena[top.next];
                    top.next += 1;
                    let (last, run) = (top.aux / 32, top.aux % 32);
                    let naux = if ev.r == last { enc(last, run + 1) } else { enc(ev.r, 1) };
                    let (s, fresh) = match tab.slot(&d, naux) {
                        Some(x) => x,
                        None => {
                            st.truncated = true;
                            continue;
                        }
                    };
                    if fresh {
                        if tab.live > budget {
                            st.truncated = true;
                            tab.st[s] = 2; // closed unexplored: costs completeness, not soundness
                            continue;
                        }
                        tab.st[s] = 1;
                        tab.dep[s] = stack.len() as u32;
                        st.states += 1;
                        let base = arena.len();
                        gen_succs(eng, &d, naux, maxrun, &mut arena, st);
                        let end = arena.len();
                        stack.push(Frame { c: d, aux: naux, ev, base, next: base, end });
                        if stack.len() as u32 > st.depth {
                            st.depth = stack.len() as u32;
                        }
                    } else if tab.st[s] == 1 {
                        // back edge: a cycle of the product, hence fair
                        let head = tab.dep[s] as usize;
                        let mut prefix: Vec<Ev> = stack[1..=head].iter().map(|f| f.ev).collect();
                        let mut lasso: Vec<Ev> = stack[head + 1..].iter().map(|f| f.ev).collect();
                        lasso.push(ev);
                        prefix.shrink_to_fit();
                        lasso.shrink_to_fit();
                        return Some(Witness { c0: [r0, r1], prefix, lasso });
                    }
                } else {
                    let f = stack.pop().unwrap();
                    if let Some((s, _)) = tab.slot(&f.c, f.aux) {
                        tab.st[s] = 2;
                    }
                    arena.truncate(f.base);
                }
            }
        }
    }
    None
}

/// successors of a frame, the robot that did not act last first, skipping the
/// robot whose run is capped
fn gen_succs(eng: &Engine, c: &Cfg, aux: u8, maxrun: u8, arena: &mut Vec<(Cfg, Ev)>, st: &mut Stats) {
    let last = aux / 32;
    let run = aux % 32;
    let order: [usize; 2] = if last == 0 { [1, 0] } else { [0, 1] };
    for i in order {
        if last as usize == i && run >= maxrun {
            continue;
        }
        if !eng.succs(c, i, arena) {
            st.truncated = true;
        }
    }
}

/// Stage B, the fallback.  The capped DFS above dives, and in this model the
/// quotient state space can be infinite (repeated ToHalf makes ever finer
/// ratios), so a DFS can descend a non-repeating chain for ever.  The fallback
/// therefore explores *breadth first* up to a state budget, keeps the subgraph
/// it explored, and looks for a strongly connected component carrying an event
/// of each robot -- exactly the search of `proof/l3_check.py` and
/// `proof/full_sweep.py`.  Both robots acting on a cycle means both complete a
/// cycle (5-phase argument), so such a component yields a fair gather-free
/// closed walk.  Edges leaving the explored set are dropped, which only removes
/// adversary power.
fn async_graph_scc(eng: &Engine, budget: usize, st: &mut Stats) -> Option<Witness> {
    let n = eng.a.n as u8;
    let mut tab = Tab::with_capacity(budget * 2);
    let mut nodes: Vec<Cfg> = Vec::new();
    let mut par: Vec<(u32, Ev)> = Vec::new(); // BFS tree: parent index, event
    let mut ehead: Vec<u32> = Vec::new();
    let mut edges: Vec<(u32, Ev)> = Vec::new();
    let mut roots: Vec<u32> = Vec::new();
    let idx_of = |tab: &mut Tab, nodes: &mut Vec<Cfg>, c: &Cfg| -> Option<(u32, bool)> {
        let (s, fresh) = tab.slot(c, 0)?;
        if fresh {
            tab.dep[s] = nodes.len() as u32;
            nodes.push(*c);
        }
        Some((tab.dep[s], fresh))
    };
    for r0 in 0..n {
        for r1 in 0..n {
            let c = start_cfg(r0, r1);
            let (i, fresh) = idx_of(&mut tab, &mut nodes, &c)?;
            if fresh {
                par.push((u32::MAX, Ev { r: 0, c: 0, t: NOT_LOOK }));
                roots.push(i);
            }
        }
    }
    let mut buf: Vec<(Cfg, Ev)> = Vec::with_capacity(64);
    let mut qi = 0usize;
    while qi < nodes.len() {
        let c = nodes[qi];
        ehead.push(edges.len() as u32);
        buf.clear();
        if !eng.succs(&c, 0, &mut buf) {
            st.truncated = true;
        }
        if !eng.succs(&c, 1, &mut buf) {
            st.truncated = true;
        }
        for (d, ev) in buf.iter() {
            if nodes.len() >= budget {
                // do not grow further; edges to unexplored states are dropped
                st.truncated = true;
                match tab.slot(d, 0) {
                    None => continue,
                    Some((s, true)) => {
                        tab.dep[s] = u32::MAX; // known, outside the explored set
                        continue;
                    }
                    Some((s, false)) => {
                        if tab.dep[s] == u32::MAX {
                            continue;
                        }
                        edges.push((tab.dep[s], *ev));
                        continue;
                    }
                }
            }
            let (i, fresh) = match idx_of(&mut tab, &mut nodes, d) {
                Some(x) => x,
                None => {
                    st.truncated = true;
                    continue;
                }
            };
            if fresh {
                par.push((qi as u32, *ev));
            }
            edges.push((i, *ev));
        }
        qi += 1;
    }
    ehead.push(edges.len() as u32);
    st.states += nodes.len() as u64;
    // Tarjan
    let nv = nodes.len();
    let mut index = vec![u32::MAX; nv];
    let mut low = vec![0u32; nv];
    let mut on = vec![false; nv];
    let mut comp = vec![u32::MAX; nv];
    let mut stack: Vec<u32> = Vec::new();
    let mut work: Vec<(u32, u32)> = Vec::new();
    let mut ctr = 0u32;
    let mut ncomp = 0u32;
    let mut best: Option<(u32, (u32, u32, Ev), (u32, u32, Ev))> = None;
    for s0 in 0..nv as u32 {
        if index[s0 as usize] != u32::MAX {
            continue;
        }
        work.push((s0, ehead[s0 as usize]));
        index[s0 as usize] = ctr;
        low[s0 as usize] = ctr;
        ctr += 1;
        stack.push(s0);
        on[s0 as usize] = true;
        while let Some(&mut (v, ref mut ei)) = work.last_mut() {
            if *ei < ehead[v as usize + 1] {
                let (w, _) = edges[*ei as usize];
                *ei += 1;
                if index[w as usize] == u32::MAX {
                    index[w as usize] = ctr;
                    low[w as usize] = ctr;
                    ctr += 1;
                    stack.push(w);
                    on[w as usize] = true;
                    work.push((w, ehead[w as usize]));
                } else if on[w as usize] {
                    low[v as usize] = low[v as usize].min(index[w as usize]);
                }
            } else {
                work.pop();
                if low[v as usize] == index[v as usize] {
                    loop {
                        let w = stack.pop().unwrap();
                        on[w as usize] = false;
                        comp[w as usize] = ncomp;
                        if w == v {
                            break;
                        }
                    }
                    ncomp += 1;
                }
                if let Some(&mut (u, _)) = work.last_mut() {
                    low[u as usize] = low[u as usize].min(low[v as usize]);
                }
            }
        }
    }
    // a component carrying an event of each robot
    let mut wit0: Vec<Option<(u32, u32, Ev)>> = vec![None; ncomp as usize];
    let mut wit1: Vec<Option<(u32, u32, Ev)>> = vec![None; ncomp as usize];
    for v in 0..nv as u32 {
        let cv = comp[v as usize];
        for e in ehead[v as usize]..ehead[v as usize + 1] {
            let (w, ev) = edges[e as usize];
            if comp[w as usize] != cv {
                continue;
            }
            let slot = if ev.r == 0 { &mut wit0 } else { &mut wit1 };
            if slot[cv as usize].is_none() {
                slot[cv as usize] = Some((v, w, ev));
            }
        }
    }
    for c in 0..ncomp as usize {
        if let (Some(e0), Some(e1)) = (wit0[c], wit1[c]) {
            best = Some((c as u32, e0, e1));
            break;
        }
    }
    let (cid, e0, e1) = best?;
    // closed walk: v0 -> u1 -e1-> v1 -> u0 -e0-> v0
    let path_in = |from: u32, to: u32| -> Option<Vec<Ev>> {
        if from == to {
            return Some(Vec::new());
        }
        let mut seen = vec![u32::MAX; nv];
        let mut pev = vec![Ev { r: 0, c: 0, t: NOT_LOOK }; nv];
        let mut q = vec![from];
        seen[from as usize] = from;
        let mut i = 0;
        while i < q.len() {
            let v = q[i];
            i += 1;
            for e in ehead[v as usize]..ehead[v as usize + 1] {
                let (w, ev) = edges[e as usize];
                if comp[w as usize] != cid || seen[w as usize] != u32::MAX {
                    continue;
                }
                seen[w as usize] = v;
                pev[w as usize] = ev;
                if w == to {
                    let mut out = Vec::new();
                    let mut x = to;
                    while x != from {
                        out.push(pev[x as usize]);
                        x = seen[x as usize];
                    }
                    out.reverse();
                    return Some(out);
                }
                q.push(w);
            }
        }
        None
    };
    let mut lasso = Vec::new();
    lasso.extend(path_in(e0.1, e1.0)?);
    lasso.push(e1.2);
    lasso.extend(path_in(e1.1, e0.0)?);
    lasso.push(e0.2);
    // prefix: the BFS tree path from the nearest initial configuration
    let mut prefix = Vec::new();
    let mut x = e0.1;
    while par[x as usize].0 != u32::MAX {
        prefix.push(par[x as usize].1);
        x = par[x as usize].0;
    }
    prefix.reverse();
    let root = nodes[x as usize];
    st.depth = st.depth.max(prefix.len() as u32 + lasso.len() as u32);
    Some(Witness { c0: [root.col[0], root.col[1]], prefix, lasso })
}

// =============================================================== self-audit
//
// An independent replay of a witness, re-derived from Section 2 of
// `paper/two-colour-impossibility.tex` and sharing no code with the search:
// exact rationals over i128, the six coordinates of the paper (pos, dest, land
// per robot) rather than the four of the search, and every legality condition
// checked rather than constructed.  A NO is only reported after this passes.

mod audit {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Q {
        pub n: i128,
        pub d: i128,
    }

    fn g128(a: i128, b: i128) -> i128 {
        let (mut a, mut b) = (a.abs(), b.abs());
        while b != 0 {
            let t = a % b;
            a = b;
            b = t;
        }
        a
    }

    impl Q {
        pub fn new(n: i128, d: i128) -> Result<Q, String> {
            if d == 0 {
                return Err("zero denominator".into());
            }
            let s = if d < 0 { -1 } else { 1 };
            let (n, d) = (n * s, d * s);
            let g = g128(n, d).max(1);
            Ok(Q { n: n / g, d: d / g })
        }
        pub fn int(n: i128) -> Q {
            Q { n, d: 1 }
        }
        fn chk(x: Option<i128>) -> Result<i128, String> {
            x.ok_or_else(|| "i128 overflow in the audit".to_string())
        }
        pub fn add(self, o: Q) -> Result<Q, String> {
            let n = Self::chk(
                Self::chk(self.n.checked_mul(o.d))?.checked_add(Self::chk(o.n.checked_mul(self.d))?),
            )?;
            Q::new(n, Self::chk(self.d.checked_mul(o.d))?)
        }
        pub fn sub(self, o: Q) -> Result<Q, String> {
            self.add(Q { n: -o.n, d: o.d })
        }
        pub fn mul(self, o: Q) -> Result<Q, String> {
            Q::new(
                Self::chk(self.n.checked_mul(o.n))?,
                Self::chk(self.d.checked_mul(o.d))?,
            )
        }
        pub fn div(self, o: Q) -> Result<Q, String> {
            if o.n == 0 {
                return Err("division by zero".into());
            }
            Q::new(
                Self::chk(self.n.checked_mul(o.d))?,
                Self::chk(self.d.checked_mul(o.n))?,
            )
        }
        pub fn le(self, o: Q) -> Result<bool, String> {
            Ok(Self::chk(self.n.checked_mul(o.d))? <= Self::chk(o.n.checked_mul(self.d))?)
        }
    }

    #[derive(Clone, Copy)]
    struct R {
        pos: Q,
        col: u8,
        phase: u8,
        ncol: u8,
        dest: Q,
        land: Q,
    }

    fn pending(r: &R) -> Option<Q> {
        match r.phase {
            PH_L => None,
            PH_EM => Some(r.land),
            _ => Some(r.dest),
        }
    }

    fn is_gathered(rs: &[R; 2]) -> bool {
        if rs[0].pos != rs[1].pos {
            return false;
        }
        let p = rs[0].pos;
        rs.iter().all(|r| match pending(r) {
            None => true,
            Some(q) => q == p,
        })
    }

    fn readable(o: &R, light: Light, n: u32, g: u8) -> bool {
        let writing = o.phase == PH_EW && o.ncol != o.col;
        match light {
            Light::Atomic => g == o.col,
            Light::Regular => {
                if writing {
                    g == o.col || g == o.ncol
                } else {
                    g == o.col
                }
            }
            Light::Safe => {
                if writing {
                    (g as u32) < n
                } else {
                    g == o.col
                }
            }
        }
    }

    pub struct Report {
        pub obs: Vec<Option<(i128, i128)>>, // observed position per event, Looks only
        pub init: [(i128, i128, u8); 2],
        pub alpha: Q,
        pub em: [u32; 2],
        pub nlook: usize,
    }

    /// Replay `w` and check every condition of the certificate definition.
    pub fn audit(a: &Algo, light: Light, no_coloc: bool, w: &Witness) -> Result<Report, String> {
        let mk = |pos: Q, col: u8| R { pos, col, phase: PH_L, ncol: col, dest: pos, land: pos };
        let mut rs = [mk(Q::int(0), w.c0[0]), mk(Q::int(1), w.c0[1])];
        if is_gathered(&rs) {
            return Err("the initial configuration is already gathered".into());
        }
        let init = [
            (rs[0].pos.n, rs[0].pos.d, rs[0].col),
            (rs[1].pos.n, rs[1].pos.d, rs[1].col),
        ];
        let mut obs = Vec::with_capacity(w.prefix.len() + w.lasso.len());
        let mut nlook = 0;
        let step = |rs: &mut [R; 2], ev: &Ev| -> Result<Option<(i128, i128)>, String> {
            let i = ev.r as usize;
            let o = 1 - i;
            if (ev.t == NOT_LOOK) == (rs[i].phase == PH_L) {
                return Err(format!(
                    "event kind does not match phase {} of robot {i}",
                    rs[i].phase
                ));
            }
            let mut seen = None;
            match rs[i].phase {
                PH_L => {
                    let (k, m) = SAMPLES[ev.t as usize];
                    let t = Q::new(k as i128, m as i128)?;
                    let p = rs[o].pos.add(t.mul(rs[o].land.sub(rs[o].pos)?)?)?;
                    // the observation must be legal
                    if rs[o].phase == PH_EM && rs[o].land != rs[o].pos {
                        let (lo, hi) = if rs[o].pos.le(rs[o].land)? {
                            (rs[o].pos, rs[o].land)
                        } else {
                            (rs[o].land, rs[o].pos)
                        };
                        if !(lo.le(p)? && p.le(hi)?) {
                            return Err("observed position is not on the flight path".into());
                        }
                    } else if p != rs[o].pos {
                        return Err("observed position is not where the other robot is".into());
                    }
                    if !readable(&rs[o], light, a.n, ev.c) {
                        return Err("observed colour is not readable off the other light".into());
                    }
                    let same = p == rs[i].pos;
                    if no_coloc && same {
                        return Err("co-located Look: a co-located rule would fire".into());
                    }
                    let (nc, mv) = a.get(same, rs[i].col as u32, ev.c as u32);
                    rs[i].ncol = nc as u8;
                    rs[i].dest = match mv {
                        M_STAY => rs[i].pos,
                        M_HALF => rs[i].pos.add(p)?.div(Q::int(2))?,
                        M_OTHER => p,
                        _ => return Err("malformed rule".into()),
                    };
                    rs[i].phase = PH_BW;
                    seen = Some((p.n, p.d));
                }
                PH_BW => rs[i].phase = PH_EW,
                PH_EW => {
                    rs[i].col = rs[i].ncol;
                    rs[i].phase = PH_BM;
                }
                PH_BM => {
                    rs[i].land = rs[i].dest; // rigid motion
                    rs[i].phase = PH_EM;
                }
                _ => {
                    rs[i].pos = rs[i].land;
                    rs[i].phase = PH_L;
                }
            }
            if is_gathered(rs) {
                return Err("the execution reaches rendezvous: not a livelock".into());
            }
            Ok(seen)
        };
        for ev in &w.prefix {
            let s = step(&mut rs, ev)?;
            if s.is_some() {
                nlook += 1;
            }
            obs.push(s);
        }
        let head = rs;
        let mut em = [0u32; 2];
        for ev in &w.lasso {
            if rs[ev.r as usize].phase == PH_EM {
                em[ev.r as usize] += 1;
            }
            let s = step(&mut rs, ev)?;
            if s.is_some() {
                nlook += 1;
            }
            obs.push(s);
        }
        if w.lasso.is_empty() {
            return Err("empty loop".into());
        }
        if em[0] < 1 || em[1] < 1 {
            return Err(format!("the loop is not fair: cycles completed {em:?}"));
        }
        // closure up to z -> alpha z + beta
        for j in 0..2 {
            if head[j].col != rs[j].col || head[j].phase != rs[j].phase || head[j].ncol != rs[j].ncol {
                return Err("the loop does not return to the same discrete state".into());
            }
        }
        let xs = [head[0].pos, head[0].dest, head[0].land, head[1].pos, head[1].dest, head[1].land];
        let ys = [rs[0].pos, rs[0].dest, rs[0].land, rs[1].pos, rs[1].dest, rs[1].land];
        let piv = (1..6).find(|&i| xs[i] != xs[0]);
        let piv = match piv {
            Some(p) => p,
            None => return Err("degenerate configuration: every coordinate coincides".into()),
        };
        let alpha = ys[piv].sub(ys[0])?.div(xs[piv].sub(xs[0])?)?;
        if alpha.n == 0 {
            return Err("the affine map is degenerate".into());
        }
        let beta = ys[0].sub(alpha.mul(xs[0])?)?;
        for i in 0..6 {
            if ys[i] != alpha.mul(xs[i])?.add(beta)? {
                return Err("the loop does not close up to an affine map of the line".into());
            }
        }
        Ok(Report { obs, init, alpha, em, nlook })
    }
}

// ================================================================ certificate

/// the five-event cycle: the kind of the k-th event of a robot
fn kind_of(k: u32) -> &'static str {
    ["L", "BW", "EW", "BM", "EM"][(k % 5) as usize]
}

fn cert_json(a: &Algo, w: &Witness, rep: &audit::Report, idx: usize) -> String {
    let mut s = String::new();
    s.push_str(&format!("{{\"idx\":{idx},\"apart\":[["));
    for me in 0..2u32 {
        if me > 0 {
            s.push_str(",[");
        }
        for seen in 0..2u32 {
            let (nc, mv) = a.get(false, me, seen);
            s.push_str(&format!("{}[{nc},{mv}]", if seen > 0 { "," } else { "" }));
        }
        s.push(']');
    }
    s.push_str(&format!(
        "],\"init\":[[{},{},{}],[{},{},{}]]",
        rep.init[0].0, rep.init[0].1, rep.init[0].2, rep.init[1].0, rep.init[1].1, rep.init[1].2
    ));
    let mut nev = [0u32; 2];
    let mut k = 0usize;
    for (name, evs) in [("prefix", &w.prefix), ("loop", &w.lasso)] {
        s.push_str(&format!(",\"{name}\":["));
        for (j, ev) in evs.iter().enumerate() {
            if j > 0 {
                s.push(',');
            }
            let r = ev.r as usize;
            s.push_str(&format!("{{\"r\":{},\"k\":\"{}\"", r, kind_of(nev[r])));
            if let Some((n, d)) = rep.obs[k] {
                s.push_str(&format!(",\"c\":{},\"p\":[{n},{d}]", ev.c));
            }
            s.push('}');
            nev[r] += 1;
            k += 1;
        }
        s.push(']');
    }
    s.push('}');
    s
}

// ======================================================================= CLI

#[derive(Parser, Debug)]
#[clap(about = "Under-approximating dual checker: LIVELOCK is a proof, silence is not", long_about = None)]
struct Cli {
    /// number of colours
    n_colors: u32,
    /// class L (no access to the relative position)
    #[clap(short = 'L')]
    class_l: bool,
    #[clap(long, value_enum, default_value = "regular")]
    light: Light,
    /// how many points of a flight segment a Look may catch (1, 3 or 7)
    #[clap(long, default_value = "7")]
    samples: usize,
    /// forbid co-located Looks, so one hit covers every filling of the
    /// co-located rules (lemma L3)
    #[clap(long)]
    no_colocated: bool,
    /// cap on consecutive events by one robot in the ASYNC search
    #[clap(long, default_value = "6")]
    maxrun: u8,
    /// state budget of the ASYNC lasso search
    #[clap(long, default_value = "20000")]
    budget: usize,
    /// also run the breadth-first + SCC fallback on the survivors
    #[clap(long)]
    graph: bool,
    /// state budget of that fallback
    #[clap(long, default_value = "60000")]
    graph_budget: usize,
    /// skip the independent replay of every witness
    #[clap(long)]
    no_audit: bool,
    #[clap(subcommand)]
    command: Command,
}

#[derive(Subcommand, Debug)]
enum Command {
    /// run the dual checker on a single algorithm given by its code string
    Verify {
        algorithm: String,
        #[clap(long)]
        events: bool,
    },
    /// enumerate the whole space and classify
    Sweep {
        #[clap(short = 'j', long)]
        threads: Option<usize>,
        /// do not quotient by the colour-permutation symmetry
        #[clap(long)]
        all: bool,
        /// write the UNKNOWN code strings here
        #[clap(long)]
        out: Option<String>,
        /// stop recording UNKNOWN code strings after this many
        #[clap(long, default_value = "200000")]
        cap_list: usize,
    },
    /// sweep the 1296 apart-rule-sets at two colours, one certificate each
    Apart {
        #[clap(long)]
        cert: Option<String>,
        #[clap(short = 'j', long)]
        threads: Option<usize>,
    },
    /// time each stage on the first `count` canonical algorithms
    Bench {
        #[clap(default_value = "20000")]
        count: u64,
    },
}

struct Outcome {
    verdict: Verdict,
    stage: Stage,
    wit: Option<Witness>,
    stats: Stats,
}

fn decide(eng: &Engine, tab: &mut Tab, budget: usize, maxrun: u8, nested: Option<usize>) -> Outcome {
    let mut st = Stats::default();
    if let Some(w) = fsync_livelock(&eng.a) {
        return Outcome { verdict: Verdict::No, stage: Stage::Fsync, wit: Some(w), stats: st };
    }
    if let Some(w) = ssync_livelock(&eng.a) {
        return Outcome { verdict: Verdict::No, stage: Stage::Ssync, wit: Some(w), stats: st };
    }
    if let Some(w) = async_lasso_capped(eng, tab, budget, maxrun, &mut st) {
        return Outcome { verdict: Verdict::No, stage: Stage::Async, wit: Some(w), stats: st };
    }
    if let Some(nb) = nested {
        if let Some(w) = async_graph_scc(eng, nb, &mut st) {
            return Outcome { verdict: Verdict::No, stage: Stage::Graph, wit: Some(w), stats: st };
        }
    }
    Outcome { verdict: Verdict::Unknown, stage: Stage::None, wit: None, stats: st }
}

fn main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    let n = cli.n_colors;
    let nsamp = match cli.samples {
        1 => 1,
        3 => 3,
        7 => 7,
        k => anyhow::bail!("--samples must be 1, 3 or 7 (got {k})"),
    };
    let nested = cli.graph.then_some(cli.graph_budget);
    match &cli.command {
        Command::Verify { algorithm, events } => {
            let a = Algo::parse(n, cli.class_l, algorithm)?;
            let eng = Engine { a, light: cli.light, no_coloc: cli.no_colocated, nsamp };
            let mut tab = Tab::with_capacity(cli.budget * 2);
            let t0 = Instant::now();
            let o = decide(&eng, &mut tab, cli.budget, cli.maxrun, nested);
            let dt = t0.elapsed();
            println!("algorithm : {}", a.code());
            println!("lights    : {:?}   colocated Looks: {}", cli.light,
                     if cli.no_colocated { "forbidden" } else { "allowed" });
            match o.verdict {
                Verdict::No => {
                    println!("verdict   : NO  (a real livelock; the algorithm does not solve rendezvous)");
                    println!("stage     : {:?}", o.stage);
                    let w = o.wit.as_ref().unwrap();
                    println!("witness   : prefix {} events, loop {} events, start colours {:?}",
                             w.prefix.len(), w.lasso.len(), w.c0);
                    match audit::audit(&a, cli.light, cli.no_colocated, w) {
                        Ok(r) => println!("audit     : PASS  ({} Looks, alpha = {}/{}, EndMoves on the loop {:?})",
                                          r.nlook, r.alpha.n, r.alpha.d, r.em),
                        Err(e) => println!("audit     : *** FAILED: {e} ***"),
                    }
                    if *events {
                        let r = audit::audit(&a, cli.light, cli.no_colocated, w).ok();
                        if let Some(r) = r {
                            println!("{}", cert_json(&a, w, &r, 0));
                        }
                    }
                }
                Verdict::Unknown => {
                    println!("verdict   : UNKNOWN  (nothing follows; NOT a claim that it works)");
                    println!("states    : {}  max depth {}  truncated {}",
                             o.stats.states, o.stats.depth, o.stats.truncated);
                }
            }
            println!("time      : {:?}", dt);
        }
        Command::Bench { count } => bench(&cli, n, nsamp, *count),
        Command::Sweep { threads, all, out, cap_list } => {
            sweep(&cli, n, nsamp, threads.unwrap_or_else(num_cpus::get), *all, out.clone(), *cap_list)?
        }
        Command::Apart { cert, threads } => {
            apart_sweep(&cli, nsamp, threads.unwrap_or_else(num_cpus::get), cert.clone())?
        }
    }
    Ok(())
}

// ==================================================================== sweeps

#[derive(Default, Clone)]
struct Tally {
    canon: u64,
    full: u64,
    no_fsync: u64,
    no_ssync: u64,
    no_async: u64,
    no_nested: u64,
    unknown: u64,
    unknown_full: u64,
    truncated: u64,
    audit_fail: u64,
    states: u64,
    maxdepth: u32,
    loops: u64,
    loop_len: u64,
}

impl Tally {
    fn merge(&mut self, o: &Tally) {
        self.canon += o.canon;
        self.full += o.full;
        self.no_fsync += o.no_fsync;
        self.no_ssync += o.no_ssync;
        self.no_async += o.no_async;
        self.no_nested += o.no_nested;
        self.unknown += o.unknown;
        self.unknown_full += o.unknown_full;
        self.truncated += o.truncated;
        self.audit_fail += o.audit_fail;
        self.states += o.states;
        self.maxdepth = self.maxdepth.max(o.maxdepth);
        self.loops += o.loops;
        self.loop_len += o.loop_len;
    }
    fn no(&self) -> u64 {
        self.no_fsync + self.no_ssync + self.no_async + self.no_nested
    }
}

#[allow(clippy::too_many_arguments)]
fn sweep(
    cli: &Cli,
    n: u32,
    nsamp: usize,
    nthreads: usize,
    all: bool,
    out: Option<String>,
    cap_list: usize,
) -> anyhow::Result<()> {
    let class_l = cli.class_l;
    let nrules = Algo::nrules(n, class_l);
    let nact = (3 * n) as u64;
    let space = nact.pow(nrules as u32);
    let (perms, inv) = permutations(n);
    let nperm = perms.len() as u64;
    eprintln!(
        "dual (under-approximating) sweep | {} colours{} | lights {:?} | {} guards | {} algorithms | {} threads",
        n, if class_l { " class L" } else { "" }, cli.light, nrules, space, nthreads
    );
    eprintln!(
        "samples {} | maxrun {} | budget {} | graph fallback {} | colocated Looks {} | audit {}",
        nsamp, cli.maxrun, cli.budget,
        if cli.graph { format!("{}", cli.graph_budget) } else { "off".into() },
        if cli.no_colocated { "forbidden" } else { "allowed" },
        if cli.no_audit { "off" } else { "on" },
    );
    let counter = AtomicU64::new(0);
    let tally = Mutex::new(Tally::default());
    let unknowns: Mutex<Vec<u64>> = Mutex::new(Vec::new());
    let failures: Mutex<Vec<(u64, String)>> = Mutex::new(Vec::new());
    const CHUNK: u64 = 1 << 14;
    let t0 = Instant::now();
    let nested = cli.graph.then_some(cli.graph_budget);
    thread::scope(|sc| {
        for _ in 0..nthreads {
            sc.spawn(|| {
                let mut tab = Tab::with_capacity(cli.budget * 2);
                let mut digits = vec![0u32; nrules];
                let mut t = Tally::default();
                let mut mine: Vec<u64> = Vec::new();
                loop {
                    let start = counter.fetch_add(CHUNK, Ordering::Relaxed);
                    if start >= space {
                        break;
                    }
                    let end = (start + CHUNK).min(space);
                    for idx in start..end {
                        let mut v = idx;
                        for d in digits.iter_mut() {
                            *d = (v % nact) as u32;
                            v /= nact;
                        }
                        let a = Algo::from_digits(n, class_l, &digits);
                        if !all && !a.is_canonical(&perms, &inv) {
                            continue;
                        }
                        let orbit = if all { 1 } else { nperm / a.stabiliser(&perms, &inv) as u64 };
                        t.canon += 1;
                        t.full += orbit;
                        let eng = Engine { a, light: cli.light, no_coloc: cli.no_colocated, nsamp };
                        let o = decide(&eng, &mut tab, cli.budget, cli.maxrun, nested);
                        t.states += o.stats.states;
                        t.maxdepth = t.maxdepth.max(o.stats.depth);
                        if o.stats.truncated {
                            t.truncated += 1;
                        }
                        match o.verdict {
                            Verdict::No => {
                                let w = o.wit.as_ref().unwrap();
                                t.loops += 1;
                                t.loop_len += w.lasso.len() as u64;
                                match o.stage {
                                    Stage::Fsync => t.no_fsync += 1,
                                    Stage::Ssync => t.no_ssync += 1,
                                    Stage::Graph => t.no_nested += 1,
                                    _ => t.no_async += 1,
                                }
                                if !cli.no_audit {
                                    if let Err(e) = audit::audit(&a, cli.light, cli.no_colocated, w) {
                                        t.audit_fail += 1;
                                        let mut f = failures.lock().unwrap();
                                        if f.len() < 32 {
                                            f.push((idx, format!("{} : {e}", a.code())));
                                        }
                                    }
                                }
                            }
                            Verdict::Unknown => {
                                t.unknown += 1;
                                t.unknown_full += orbit;
                                if mine.len() < cap_list {
                                    mine.push(idx);
                                }
                            }
                        }
                    }
                }
                tally.lock().unwrap().merge(&t);
                unknowns.lock().unwrap().extend_from_slice(&mine);
            });
        }
    });
    let dt = t0.elapsed();
    let t = tally.lock().unwrap().clone();
    let mut unk = unknowns.lock().unwrap().clone();
    unk.sort_unstable();
    println!("algorithms considered   : {}{}", t.canon,
             if all { String::new() } else { format!("   ({} with colour renamings)", t.full) });
    println!("NO  by exact FSYNC      : {}", t.no_fsync);
    println!("NO  by exact SSYNC      : {}", t.no_ssync);
    println!("NO  by ASYNC lasso      : {}", t.no_async);
    println!("NO  by ASYNC graph+SCC  : {}", t.no_nested);
    println!("NO  total               : {}", t.no());
    println!("UNKNOWN (nothing shown) : {}{}", t.unknown,
             if all { String::new() } else { format!("   ({} with colour renamings)", t.unknown_full) });
    println!("  of which budget-bound : {}", t.truncated);
    println!("audit failures          : {}{}", t.audit_fail,
             if t.audit_fail > 0 { "   *** UNSOUND, see below ***" } else { "" });
    for (i, m) in failures.lock().unwrap().iter() {
        println!("   idx {i}: {m}");
    }
    println!("ASYNC states explored   : {}  (max depth {})", t.states, t.maxdepth);
    if t.loops > 0 {
        println!("mean loop length        : {:.1} events", t.loop_len as f64 / t.loops as f64);
    }
    println!("wall time               : {:.2?}   ({:.3} us per algorithm considered)",
             dt, dt.as_secs_f64() * 1e6 / t.canon.max(1) as f64);
    if let Some(path) = out {
        let mut f = std::fs::File::create(&path)?;
        let mut digits = vec![0u32; nrules];
        for &idx in &unk {
            let mut v = idx;
            for d in digits.iter_mut() {
                *d = (v % nact) as u32;
                v /= nact;
            }
            writeln!(f, "{}", Algo::from_digits(n, class_l, &digits).code())?;
        }
        println!("UNKNOWN codes written to {path} ({} of {} recorded)", unk.len(), t.unknown);
    }
    Ok(())
}

/// The 1296 apart-rule-sets at two colours, no co-located Look, one certificate
/// each in the schema of `proof/certificate.json`.
fn apart_sweep(cli: &Cli, nsamp: usize, nthreads: usize, cert: Option<String>) -> anyhow::Result<()> {
    if cli.n_colors != 2 || cli.class_l {
        anyhow::bail!("apart sweep is defined for `2` colours, distance aware");
    }
    eprintln!(
        "apart sweep: 1296 apart-rule-sets, lights {:?}, no co-located Look, samples {}, maxrun {}, budget {}",
        cli.light, nsamp, cli.maxrun, cli.budget
    );
    let counter = AtomicU64::new(0);
    let results: Mutex<Vec<(usize, Stage, usize, usize, Option<String>, Option<String>)>> =
        Mutex::new(Vec::new());
    let nested = cli.graph.then_some(cli.graph_budget);
    let t0 = Instant::now();
    thread::scope(|sc| {
        for _ in 0..nthreads {
            sc.spawn(|| {
                let mut tab = Tab::with_capacity(cli.budget * 2);
                let mut mine = Vec::new();
                loop {
                    let k = counter.fetch_add(1, Ordering::Relaxed) as usize;
                    if k >= 1296 {
                        break;
                    }
                    // the index of `proof/full_sweep.py`: quad[me*2+seen], most
                    // significant first, each digit being move*2 + colour
                    let mut a = Algo::new(2, false);
                    let mut v = k;
                    for q in (0..4).rev() {
                        let d = (v % 6) as u32;
                        v /= 6;
                        a.nc[4 + q] = (d % 2) as u8;
                        a.mv[4 + q] = (d / 2) as u8;
                    }
                    let eng = Engine { a, light: cli.light, no_coloc: true, nsamp };
                    let o = decide(&eng, &mut tab, cli.budget, cli.maxrun, nested);
                    match o.verdict {
                        Verdict::No => {
                            let w = o.wit.as_ref().unwrap();
                            match audit::audit(&a, cli.light, true, w) {
                                Ok(r) => mine.push((k, o.stage, w.prefix.len(), w.lasso.len(),
                                                    Some(cert_json(&a, w, &r, k)), None)),
                                Err(e) => mine.push((k, o.stage, w.prefix.len(), w.lasso.len(), None, Some(e))),
                            }
                        }
                        Verdict::Unknown => mine.push((k, Stage::None, 0, 0, None, None)),
                    }
                }
                results.lock().unwrap().extend(mine);
            });
        }
    });
    let dt = t0.elapsed();
    let mut r = results.lock().unwrap().clone();
    r.sort_by_key(|x| x.0);
    let mut by_stage = [0usize; 5];
    let mut unknown = Vec::new();
    let mut bad = Vec::new();
    let mut lens = Vec::new();
    for (k, s, _pre, lp, _c, err) in &r {
        match s {
            Stage::Fsync => by_stage[0] += 1,
            Stage::Ssync => by_stage[1] += 1,
            Stage::Async => by_stage[2] += 1,
            Stage::Graph => by_stage[4] += 1,
            Stage::None => {
                by_stage[3] += 1;
                unknown.push(*k);
            }
        }
        if let Some(e) = err {
            bad.push((*k, e.clone()));
        }
        if *lp > 0 {
            lens.push(*lp);
        }
    }
    println!("apart-rule-sets refuted by exact FSYNC : {}", by_stage[0]);
    println!("                          exact SSYNC : {}", by_stage[1]);
    println!("                          ASYNC lasso : {}", by_stage[2]);
    println!("                          graph + SCC : {}", by_stage[4]);
    println!("UNKNOWN                               : {}   {:?}", by_stage[3], unknown);
    println!("audit failures                        : {}", bad.len());
    for (k, e) in bad.iter().take(20) {
        println!("   rule-set {k}: {e}");
    }
    if !lens.is_empty() {
        lens.sort_unstable();
        println!("loop length: min {}, max {}, total {} events", lens[0], lens[lens.len() - 1],
                 lens.iter().sum::<usize>());
    }
    println!("wall time: {:.2?}", dt);
    if let Some(path) = cert {
        let mut f = std::fs::File::create(&path)?;
        write!(f, "[")?;
        let mut first = true;
        for (_, _, _, _, c, _) in &r {
            if let Some(c) = c {
                if !first {
                    write!(f, ",")?;
                }
                first = false;
                write!(f, "{c}")?;
            }
        }
        writeln!(f, "]")?;
        println!("certificate written to {path}");
    }
    Ok(())
}

fn bench(cli: &Cli, n: u32, nsamp: usize, count: u64) {
    let class_l = cli.class_l;
    let nrules = Algo::nrules(n, class_l);
    let nact = (3 * n) as u64;
    let space = nact.pow(nrules as u32);
    let (perms, inv) = permutations(n);
    let mut algos = Vec::new();
    let mut digits = vec![0u32; nrules];
    let mut idx = 0u64;
    // a spread-out sample of canonical algorithms
    let stride = (space / count.max(1)).max(1);
    while algos.len() < count as usize && idx < space {
        let mut v = idx;
        for d in digits.iter_mut() {
            *d = (v % nact) as u32;
            v /= nact;
        }
        let a = Algo::from_digits(n, class_l, &digits);
        if a.is_canonical(&perms, &inv) {
            algos.push(a);
        }
        idx += stride;
    }
    let m = algos.len() as f64;
    let mut tab = Tab::with_capacity(cli.budget * 2);
    let t = Instant::now();
    let mut nf = 0;
    for a in &algos {
        if fsync_livelock(a).is_some() {
            nf += 1;
        }
    }
    let d_f = t.elapsed();
    let rest: Vec<Algo> = algos.iter().filter(|a| fsync_livelock(a).is_none()).cloned().collect();
    let t = Instant::now();
    let mut ns = 0;
    for a in &rest {
        if ssync_livelock(a).is_some() {
            ns += 1;
        }
    }
    let d_s = t.elapsed();
    let rest2: Vec<Algo> = rest.iter().filter(|a| ssync_livelock(a).is_none()).cloned().collect();
    let mut st = Stats::default();
    let t = Instant::now();
    let mut na = 0;
    for a in &rest2 {
        let eng = Engine { a: *a, light: cli.light, no_coloc: cli.no_colocated, nsamp };
        if async_lasso_capped(&eng, &mut tab, cli.budget, cli.maxrun, &mut st).is_some() {
            na += 1;
        }
    }
    let d_a = t.elapsed();
    println!("sample of {} canonical algorithms", algos.len());
    println!("exact FSYNC : {:>8} NO   {:>9.3} us each   ({:.3} us amortised over the sample)",
             nf, d_f.as_secs_f64() * 1e6 / m, d_f.as_secs_f64() * 1e6 / m);
    println!("exact SSYNC : {:>8} NO   {:>9.3} us each over {} survivors  ({:.3} us amortised)",
             ns, d_s.as_secs_f64() * 1e6 / rest.len().max(1) as f64, rest.len(),
             d_s.as_secs_f64() * 1e6 / m);
    println!("ASYNC lasso : {:>8} NO   {:>9.3} us each over {} survivors  ({:.3} us amortised)",
             na, d_a.as_secs_f64() * 1e6 / rest2.len().max(1) as f64, rest2.len(),
             d_a.as_secs_f64() * 1e6 / m);
    println!("ASYNC states explored {} (max depth {}), UNKNOWN after all three: {}",
             st.states, st.depth, rest2.len() - na);
    println!("total {:.3} us per algorithm", (d_f + d_s + d_a).as_secs_f64() * 1e6 / m);
}
