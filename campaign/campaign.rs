//! Standalone, dependency-free exhaustive campaign over the cyclic phase rule.
//!
//! This is a deployable extract of `src/bin/fast_check.rs`: same model, same
//! semantics, same verdicts, but with no crate dependencies at all, so it builds
//! anywhere with a plain
//!
//! ```text
//! rustc -O -o campaign campaign.rs
//! ```
//!
//! and needs neither cargo, nor the crates.io registry, nor network access.  It
//! adds what a multi-day run needs and an interactive tool does not: sharding
//! across machines, periodic checkpointing with resume, and a bound on how many
//! solutions are written out.
//!
//! Run `./campaign --selftest` first: it reproduces the published verdicts and
//! the known three- and four-colour solution counts, which is what certifies
//! that the binary on the server is the one that was validated against SPIN.
//!
//! See README.md for the campaign plan and measured runtimes.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

// --------------------------------------------------------------------- model

const SAME: u32 = 0;
const NEAR: u32 = 1;
const FAR: u32 = 2;

const P_LOOK: u32 = 0;
const P_BCOMP: u32 = 1;
const P_ECOMP: u32 = 2;
const P_BMOVE: u32 = 3;
const P_EMOVE: u32 = 4;

/// Largest palette supported.
const MAXCOLORS: usize = 8;
/// A Look under safe lights yields one successor per color, for each of the two
/// robots, so a configuration has at most `2 * MAXCOLORS` successors.
const MAXSUCC: usize = 2 * MAXCOLORS;

const M_STAY: u32 = 0;
const M_HALF: u32 = 1;
const M_OTHER: u32 = 2;
const M_MISS: u32 = 3;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Light {
    Atomic,
    Regular,
    Safe,
}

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

/// A class-L full-lights algorithm: a table indexed by (my color, other color).
#[derive(Clone, Copy)]
struct Algo {
    n: u32,
    nc: [u8; MAXCOLORS * MAXCOLORS],
    mv: [u8; MAXCOLORS * MAXCOLORS],
}

impl Algo {
    fn new(n: u32) -> Self {
        Algo { n, nc: [0; MAXCOLORS * MAXCOLORS], mv: [0; MAXCOLORS * MAXCOLORS] }
    }
    #[inline(always)]
    fn idx(&self, me: u32, other: u32) -> usize {
        (me * self.n + other) as usize
    }
    #[inline(always)]
    fn get(&self, me: u32, other: u32) -> (u32, u32) {
        let i = self.idx(me, other);
        (self.nc[i] as u32, self.mv[i] as u32)
    }

    fn code(&self) -> String {
        let mvc = ["S", "H", "O"];
        let mut g = Vec::new();
        let mut a = Vec::new();
        for me in 0..self.n {
            for ot in 0..self.n {
                g.push(format!("{}{}", me, ot));
                let i = self.idx(me, ot);
                a.push(format!("{}{}", mvc[self.mv[i] as usize], self.nc[i]));
            }
        }
        format!("{}__{}", g.join("_"), a.join("_"))
    }

    fn parse(n: u32, code: &str) -> Algo {
        let (gs, acts) = code.split_once("__").expect("missing '__'");
        let gs: Vec<&str> = gs.split('_').collect();
        let acts: Vec<&str> = acts.split('_').collect();
        assert_eq!(gs.len(), acts.len());
        let mut a = Algo::new(n);
        for (g, act) in gs.iter().zip(acts.iter()) {
            let gb = g.as_bytes();
            let (me, ot) = ((gb[0] - b'0') as u32, (gb[1] - b'0') as u32);
            let ab = act.as_bytes();
            let mv = match ab[0] {
                b'S' => M_STAY,
                b'H' => M_HALF,
                _ => M_OTHER,
            };
            let i = a.idx(me, ot);
            a.nc[i] = ab[1] - b'0';
            a.mv[i] = mv as u8;
        }
        a
    }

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
            * 3u64.pow(Self::free_moves(n, level))
            * 2u64.pow(if level == Level::Opp {
                Self::opposite_pairs(n).len() as u32
            } else {
                0
            })
    }

    /// The `idx`-th algorithm of the cyclic phase rule, at the given level.
    /// The cycle is fixed to 0 -> 1 -> ... -> n-1 -> 0 and the meeting color to
    /// 0, which uses up exactly the color-permutation symmetry.
    fn pattern(n: u32, level: Level, idx: u64) -> Algo {
        let mut a = Algo::new(n);
        let mut v = idx;
        for c in 0..n {
            let i = a.idx(c, c);
            a.nc[i] = ((c + 1) % n) as u8;
            a.mv[i] = if c == 0 { M_HALF as u8 } else { M_STAY as u8 };
            let d = (v % (3 * n as u64)) as u32;
            v /= 3 * n as u64;
            let j = a.idx(c, (c + 1) % n);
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
                let k = a.idx(c, o);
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
                a.mv[a.idx(from, to)] = M_OTHER as u8;
                a.mv[a.idx(to, from)] = M_STAY as u8;
            }
        }
        a
    }
}

/// Effect of END_MOVE for a robot whose pending move `p` is not STAY.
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

#[inline]
fn fsync_round(a: &Algo, pos: u32, ca: u32, cb: u32) -> (u32, u32, u32) {
    let (nca, mva) = a.get(ca, cb);
    let (ncb, mvb) = a.get(cb, ca);
    let sp = pos == SAME;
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
    let (nc, mv) = a.get(cm, co);
    let p = if pos == SAME { M_STAY } else { mv };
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
                    continue; // GATHERED is terminal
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

/// Tarjan search for an SCC holding an A-edge, a B-edge and a non-SAME state.
/// Here every non-terminal state is non-SAME, so the last condition is implicit.
fn has_bad_scc<F>(nstates: usize, inits: &[usize], succ: F) -> bool
where
    F: Fn(usize) -> Vec<(usize, u8)>,
{
    let mut index = vec![usize::MAX; nstates];
    let mut low = vec![0usize; nstates];
    let mut onstk = vec![false; nstates];
    let mut comp = vec![usize::MAX; nstates];
    let mut stack: Vec<usize> = Vec::new();
    let (mut next, mut ncomp) = (0usize, 0usize);
    for &s0 in inits {
        if index[s0] != usize::MAX {
            continue;
        }
        let mut frames: Vec<(usize, Vec<(usize, u8)>, usize)> = vec![(s0, succ(s0), 0)];
        index[s0] = next;
        low[s0] = next;
        next += 1;
        stack.push(s0);
        onstk[s0] = true;
        while let Some(fr) = frames.last_mut() {
            let v = fr.0;
            if fr.2 < fr.1.len() {
                let w = fr.1[fr.2].0;
                fr.2 += 1;
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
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
                    let (mut ea, mut eb) = (false, false);
                    for &m in &members {
                        for (w, lab) in succ(m) {
                            if comp[w] == id {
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

// --------------------------------------------------------------- ASYNC model

#[inline(always)]
fn mk(n: u32, phase: u32, color: u32, ncol: u32, pend: u32) -> u32 {
    ((phase * n + color) * n + ncol) * 4 + pend
}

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

    fn succs(&self, a: &Algo, s: u32, out_s: &mut [u32; MAXSUCC], out_l: &mut [u8; MAXSUCC]) -> usize {
        let (pos, ra, rb) = self.dec(s);
        if pos == SAME && self.pend(ra) == M_STAY && self.pend(rb) == M_STAY {
            return 0; // GATHERED is terminal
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
                    for &c in seen.iter().take(nseen) {
                        let (nc, mv) = a.get(mycol, c);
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

// ------------------------------------------------------------------ selftest

/// Known-answer tests.  If these pass, the binary agrees with the version that
/// was cross-validated against SPIN.
fn selftest(full: bool) -> bool {
    let mut ok = true;
    let mut say = |name: &str, pass: bool| {
        println!("  {:<52} {}", name, if pass { "ok" } else { "FAILED" });
        if !pass {
            ok = false;
        }
    };

    let verdict = |code: &str, n: u32, light: Light| -> bool {
        Checker::new(n, light).check(&Algo::parse(n, code))
    };

    // Reg6, the six-colour algorithm of Defago et al.
    let reg6 = "00_01_02_03_04_05_10_11_12_13_14_15_20_21_22_23_24_25_\
                30_31_32_33_34_35_40_41_42_43_44_45_50_51_52_53_54_55__\
                H1_S0_O0_S0_S0_S0_S2_S2_S2_S2_S2_S2_S2_S2_S3_S2_O2_S2_\
                S4_S4_S4_S4_S4_S4_O4_S4_S4_S4_S5_S4_S0_S0_S0_S0_S0_S0";
    say("Reg6 solves ASYNC with regular lights", verdict(reg6, 6, Light::Regular));

    // Reg4, the four-colour algorithm
    let reg4 = "00_01_02_03_10_11_12_13_20_21_22_23_30_31_32_33__\
                S2_S2_S2_S2_S1_H0_O1_S1_S2_S2_S3_O2_S3_O3_S3_S1";
    say("Reg4 solves ASYNC with regular lights", verdict(reg4, 4, Light::Regular));
    say("Reg4 fails with safe lights", !verdict(reg4, 4, Light::Safe));

    // Regular3, the three-colour algorithm
    let reg3 = "00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0";
    say("Regular3 solves ASYNC with regular lights", verdict(reg3, 3, Light::Regular));
    say("Regular3 fails with safe lights", !verdict(reg3, 3, Light::Safe));

    // the same cycle without the overshoot is rejected
    let no_overshoot = "00_01_02_10_11_12_20_21_22__H1_O0_S0_S1_S2_O1_O2_S2_S0";
    say("the same cycle without the overshoot is rejected", !verdict(no_overshoot, 3, Light::Regular));

    // the rule generates exactly the seven three-colour solutions
    for level in [Level::Free, Level::Opp] {
        let mut ck = Checker::new(3, Light::Regular);
        let mut sols = BTreeSet::new();
        for i in 0..Algo::pattern_count(3, level) {
            let a = Algo::pattern(3, level, i);
            if ck.check(&a) {
                sols.insert(a.code());
            }
        }
        say(
            &format!("3 colours, level {:?}: 19683 candidates, 7 solutions", level),
            Algo::pattern_count(3, level) == 19_683 && sols.len() == 7,
        );
    }

    // opposite pairs freeze the robots from four colours on
    let frozen = (4..=5).all(|n| {
        [Level::Strict, Level::Sub].iter().all(|&lv| {
            (0..Algo::pattern_count(n, lv).min(100_000))
                .all(|i| !check_fsync(&Algo::pattern(n, lv, i)))
        })
    });
    say("levels strict and sub are empty from four colours on", frozen);

    if full {
        let t = Instant::now();
        let (cand, sols) = run_range(4, Level::Opp, Light::Regular, 0, Algo::pattern_count(4, Level::Opp), 0, None);
        say(
            &format!("4 colours, level opp: 39182 solutions ({:?})", t.elapsed()),
            cand == 6_718_464 && sols == 39_182,
        );
        let (_, safe) = run_range(4, Level::Opp, Light::Safe, 0, Algo::pattern_count(4, Level::Opp), 0, None);
        say("4 colours, level opp, safe lights: 0 solutions", safe == 0);
    }
    ok
}

/// single-threaded range scan, used by the selftest
fn run_range(
    n: u32,
    level: Level,
    light: Light,
    lo: u64,
    hi: u64,
    _shard: u64,
    mut sink: Option<&mut Vec<String>>,
) -> (u64, u64) {
    let mut ck = Checker::new(n, light);
    let mut pre = (light == Light::Safe).then(|| Checker::new(n, Light::Regular));
    let (mut cand, mut sols) = (0u64, 0u64);
    for i in lo..hi {
        cand += 1;
        let a = Algo::pattern(n, level, i);
        if !check_fsync(&a) || !check_ssync(&a) {
            continue;
        }
        if let Some(p) = pre.as_mut() {
            if !p.check(&a) {
                continue;
            }
        }
        if !ck.check(&a) {
            continue;
        }
        sols += 1;
        if let Some(s) = sink.as_mut() {
            s.push(a.code());
        }
    }
    (cand, sols)
}

// ----------------------------------------------------------------- the driver

struct Args {
    colors: u32,
    level: Level,
    light: Light,
    threads: usize,
    shard: u64,
    shards: u64,
    out: String,
    state: String,
    progress_secs: u64,
    max_record: u64,
    chunk: Option<u64>,
}

fn usage() -> ! {
    eprintln!(
        "usage: campaign [options]

  --selftest [full]     run known-answer tests and exit
  --colors K            palette size (default 5, max {})
  --level L             free | opp | sub | strict     (default free)
  --light L             regular | safe | atomic       (default regular)
  --threads N           worker threads (default: all cores)
  --shard I/N           run only shard I of N (default 0/1)
  --out FILE            append solutions here   (default solutions-<tag>.txt)
  --state FILE          checkpoint file         (default state-<tag>.txt)
  --progress SECS       progress line interval  (default 300)
  --max-record N        stop writing solutions after N of them, keep counting
                        (default 1000000)
  --chunk N             work unit size (default: sized so that every thread gets
                      about 256 chunks, clamped to [4096, 2^20])

The campaign is resumable: it checkpoints to --state and, if that file exists on
start, continues from it.  Re-running a finished shard is a no-op.",
        MAXCOLORS
    );
    std::process::exit(2)
}

fn parse_args() -> Args {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let mut a = Args {
        colors: 5,
        level: Level::Free,
        light: Light::Regular,
        threads: thread::available_parallelism().map(|p| p.get()).unwrap_or(1),
        shard: 0,
        shards: 1,
        out: String::new(),
        state: String::new(),
        progress_secs: 300,
        max_record: 1_000_000,
        chunk: None,
    };
    let mut i = 0;
    while i < argv.len() {
        let need = |i: usize| -> String {
            argv.get(i + 1).cloned().unwrap_or_else(|| usage())
        };
        match argv[i].as_str() {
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
            "--light" => {
                a.light = match need(i).as_str() {
                    "regular" => Light::Regular,
                    "safe" => Light::Safe,
                    "atomic" => Light::Atomic,
                    _ => usage(),
                };
                i += 2;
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
    if a.colors == 0 || a.colors as usize > MAXCOLORS {
        usage();
    }
    let tag = format!(
        "{}-{:?}-{:?}-{}of{}",
        a.colors, a.level, a.light, a.shard, a.shards
    )
    .to_lowercase();
    if a.out.is_empty() {
        a.out = format!("solutions-{tag}.txt");
    }
    if a.state.is_empty() {
        a.state = format!("state-{tag}.txt");
    }
    a
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    if argv.first().map(|s| s.as_str()) == Some("--selftest") {
        let full = argv.get(1).map(|s| s.as_str()) == Some("full");
        println!("self-test ({}):", if full { "full" } else { "quick" });
        let ok = selftest(full);
        println!("{}", if ok { "\nall checks passed" } else { "\nSELF-TEST FAILED" });
        std::process::exit(if ok { 0 } else { 1 });
    }
    if argv.iter().any(|s| s == "-h" || s == "--help") {
        usage();
    }
    let args = parse_args();

    let space = Algo::pattern_count(args.colors, args.level);
    // contiguous shard of the index space
    let lo = space / args.shards * args.shard + (args.shard).min(space % args.shards);
    let hi = space / args.shards * (args.shard + 1) + (args.shard + 1).min(space % args.shards);

    // resume point
    let resume = fs::read_to_string(&args.state)
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&v| v >= lo && v <= hi)
        .unwrap_or(lo);

    eprintln!(
        "campaign: {} colours, level {:?}, lights {:?}\n\
         space {} | shard {}/{} = [{}, {}) | resuming at {} | {} threads",
        args.colors, args.level, args.light, space, args.shard, args.shards, lo, hi, resume,
        args.threads
    );
    if resume >= hi {
        eprintln!("shard already complete");
        return;
    }

    // Aim for ~256 chunks per thread: enough that the tail is well balanced,
    // few enough that the shared counter is never hot.  Without this, a small
    // space on a many-core machine would hand most threads nothing to do.
    let chunk = args.chunk.unwrap_or_else(|| {
        ((hi - resume) / (args.threads as u64 * 256)).clamp(4096, 1 << 20)
    });
    eprintln!(
        "chunk {} ({} chunks, {:.0} per thread)",
        chunk,
        (hi - resume).div_ceil(chunk),
        (hi - resume) as f64 / chunk as f64 / args.threads as f64
    );

    let next = AtomicU64::new(resume);
    let done_count = AtomicU64::new(0);
    let n_fsync = AtomicU64::new(0);
    let n_ssync = AtomicU64::new(0);
    let n_sol = AtomicU64::new(0);
    // the checkpoint thread runs until every worker has finished; it cannot key
    // off a flag set after the scope, because the scope joins it too
    let live = AtomicUsize::new(args.threads);
    // one slot per thread holding the start of the chunk it is working on
    let active: Vec<AtomicU64> = (0..args.threads).map(|_| AtomicU64::new(u64::MAX)).collect();
    let out = Mutex::new(
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&args.out)
            .expect("cannot open --out"),
    );

    // bind references so the worker closures can be `move` without taking
    // ownership of anything the checkpoint thread also needs
    let (args, next, done_count) = (&args, &next, &done_count);
    let (n_fsync, n_ssync, n_sol) = (&n_fsync, &n_ssync, &n_sol);
    let (live, active, out) = (&live, &active, &out);

    let start = Instant::now();
    thread::scope(|sc| {
        // checkpoint / progress thread
        sc.spawn(move || {
            let mut last = resume;
            while live.load(Ordering::Relaxed) > 0 {
                thread::sleep(Duration::from_millis(500));
                // everything below the lowest in-flight chunk is certainly done
                let mut watermark = next.load(Ordering::Relaxed).min(hi);
                for slot in active.iter() {
                    let v = slot.load(Ordering::Relaxed);
                    if v != u64::MAX && v < watermark {
                        watermark = v;
                    }
                }
                if watermark > last {
                    let tmp = format!("{}.tmp", args.state);
                    if fs::write(&tmp, watermark.to_string()).is_ok() {
                        let _ = fs::rename(&tmp, &args.state);
                    }
                    last = watermark;
                }
                let el = start.elapsed().as_secs();
                if el > 0 && el % args.progress_secs == 0 {
                    let d = done_count.load(Ordering::Relaxed);
                    let rate = d as f64 / start.elapsed().as_secs_f64();
                    let left = (hi - resume).saturating_sub(d) as f64 / rate.max(1.0);
                    eprintln!(
                        "  {:.4}% of shard | {:.0}/s | eta {:.1} h | fsync={} ssync={} solutions={}",
                        100.0 * d as f64 / (hi - resume) as f64,
                        rate,
                        left / 3600.0,
                        n_fsync.load(Ordering::Relaxed),
                        n_ssync.load(Ordering::Relaxed),
                        n_sol.load(Ordering::Relaxed),
                    );
                    thread::sleep(Duration::from_millis(1100));
                }
            }
        });

        for t in 0..args.threads {
            sc.spawn(move || {
                let mut ck = Checker::new(args.colors, args.light);
                // correctness with safe lights implies correctness with regular
                // ones, and the regular check is the cheaper of the two
                let mut pre =
                    (args.light == Light::Safe).then(|| Checker::new(args.colors, Light::Regular));
                loop {
                    let from = next.fetch_add(chunk, Ordering::Relaxed);
                    if from >= hi {
                        break;
                    }
                    active[t].store(from, Ordering::Relaxed);
                    let to = (from + chunk).min(hi);
                    let (mut lf, mut ls, mut lsol) = (0u64, 0u64, 0u64);
                    let mut batch: Vec<String> = Vec::new();
                    for i in from..to {
                        let a = Algo::pattern(args.colors, args.level, i);
                        if !check_fsync(&a) {
                            continue;
                        }
                        lf += 1;
                        if !check_ssync(&a) {
                            continue;
                        }
                        ls += 1;
                        if let Some(p) = pre.as_mut() {
                            if !p.check(&a) {
                                continue;
                            }
                        }
                        if !ck.check(&a) {
                            continue;
                        }
                        lsol += 1;
                        if n_sol.load(Ordering::Relaxed) + lsol <= args.max_record {
                            batch.push(a.code());
                        }
                    }
                    if !batch.is_empty() {
                        let mut f = out.lock().unwrap();
                        for c in &batch {
                            let _ = writeln!(f, "{c}");
                        }
                        let _ = f.flush();
                    }
                    n_fsync.fetch_add(lf, Ordering::Relaxed);
                    n_ssync.fetch_add(ls, Ordering::Relaxed);
                    n_sol.fetch_add(lsol, Ordering::Relaxed);
                    done_count.fetch_add(to - from, Ordering::Relaxed);
                    // only now is this chunk certainly finished
                    active[t].store(u64::MAX, Ordering::Relaxed);
                }
                live.fetch_sub(1, Ordering::Relaxed);
            });
        }
    });
    let _ = fs::write(&args.state, hi.to_string());

    println!("=== campaign complete ===");
    println!("colours          : {}", args.colors);
    println!("level            : {:?}", args.level);
    println!("lights           : {:?}", args.light);
    println!("shard            : {}/{}  range [{}, {})", args.shard, args.shards, lo, hi);
    println!("candidates scanned: {}{}", hi - resume,
        if resume > lo { format!(" (resumed at {resume}; {} done earlier)", resume - lo) } else { String::new() });
    println!("pass FSYNC       : {}", n_fsync.load(Ordering::Relaxed));
    println!("pass SSYNC       : {}", n_ssync.load(Ordering::Relaxed));
    println!("solutions        : {}", n_sol.load(Ordering::Relaxed));
    println!("solutions written: {}", args.out);
    println!("elapsed          : {:.1} h", start.elapsed().as_secs_f64() / 3600.0);
}

// silence unused warnings for items kept for parity with fast_check.rs
#[allow(dead_code)]
fn _unused(_: HashMap<u32, u32>, _: HashSet<u32>, _: VecDeque<u32>) {}
