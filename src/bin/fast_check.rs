//! `fast_check` — a fast, self-contained explicit-state model checker for the
//! two-robot rendezvous model of this project.
//!
//! It decides one algorithm in tens of microseconds, where invoking SPIN takes
//! seconds, which is what makes exhaustive searches of models such as `full 3`
//! (387 million algorithms) a matter of seconds rather than years.  Its abstract
//! transition relation implements the *simulation obligation* that the Promela
//! model of `src/promela` describes: every transition the exact model can take
//! must have a matching abstract one, so that a PASS is a proof.
//!
//! An earlier version of this file transcribed `Robots.pml` line for line and
//! did **not** discharge that obligation; the history is recorded below because
//! a checker whose PASS stopped being a proof is worth remembering.
//!
//! # Why
//!
//! `fast_check` is meant to over-approximate, so that PASS is a proof.  It did
//! not: six three-colour distance-aware algorithms were certified PASS by it
//! and refuted by the under-approximating `lasso_check`, whose refutations were
//! validated independently by `scripts/check_certificate_n.py`.  Two defects,
//! both of them restrictions of the adversary rather than relaxations:
//!
//! 1. **Which rule fires.**  `fast_check` selects the co-located rule exactly
//!    when the *position class* is SAME.  The model selects it when the Look
//!    *observes* the other robot at the looker's own position, and an
//!    observation is not a position: a Look may catch a robot anywhere along
//!    its flight path.  While the robots are apart the other may be seen at the
//!    looker's position, and while they are together it may be seen away from
//!    it.  Offering only one rule is an under-approximation at that step.
//!
//! 2. **Where a completing move lands.**  `end_move` sends ToOther to SAME and
//!    otherwise keeps the position class, so from SAME the robots can never
//!    separate and a move computed while apart is forced to land on the other
//!    robot.  Whether a completing move lands on the other robot depends on
//!    when its destination was computed and on what has happened since.
//!
//! The two interact: repairing either alone leaves the witnesses certified.
//!
//! # The corrected relation
//!
//! Write `τ(r)` for the robot's *effective target*: its observed/computed
//! destination while it is computing or moving, and its own position while it
//! is at a Look.  `τ` does not change across an `END_MOVE` of the same robot,
//! which is what makes the `END_MOVE` clauses below exact.  The abstraction is
//!
//! * position class `SAME` iff the two positions coincide, `APART` otherwise
//!   (`FAR` is deleted — see *Rigidity*);
//! * `pend_i` = `STAY` iff `τ_i = pos_i`, `OTHER` iff `τ_i = pos_o`, `HALF` iff
//!   `τ_i` is the midpoint, `MISS` otherwise.  At `SAME` the first three name
//!   the same point, so they are *one* abstract value: `enc` normalises
//!   `HALF`,`OTHER` → `STAY` whenever the class is `SAME`.
//!
//! After that normalisation `GATHERED ⟺ SAME ∧ both STAY` is exact, and so is
//! "the other robot is in flight" ⟺ `phase_o = eMove ∧ pend_o ≠ STAY`.
//!
//! `Look` (see `Checker::succs`): the rule selector and the destination are
//! both functions of the *same* observed point `p`.  If `p = pos_i` the
//! co-located rule fires **and** all three moves compute `pos_i`, so the
//! pending is `STAY` unconditionally.  With the other robot stationary `p` is
//! forced and the step is exact; with it in flight `pos_i ∈ [pos_o, τ_o]` is
//! not a function of the abstract state, so both rules must be offered, and on
//! the apart branch a `ToHalf`/`ToOther` destination may be any of the three
//! classes.  `fast_check` offers one rule and collapses the destination to
//! `MISS`; both are restrictions.
//!
//! `END_MOVE` (see `em_spec`): `pos_i ← τ_i` with `τ_i` unchanged, so the new
//! class is `SAME` iff `pend_i = OTHER` — exact, including from `MISS`.  For
//! the other robot the three named points move underneath it, and three cells
//! of the table are genuinely undecidable in this vocabulary; there the
//! abstraction branches.  `fast_check` implements one cell and sends the rest
//! to `MISS`.
//!
//! The vocabulary does not grow: same two classes, same four pendings.  Only
//! which transitions each event offers changes.  Measured, the reachable graph
//! *shrinks* by about 30% — the `SAME` normalisation collapses more states than
//! the new nondeterminism creates.
//!
//! # Rigidity
//!
//! This binary models **rigid** motion (`land = dest`), and `FAR` is deleted
//! from the asynchronous state space.  That is a decision, not an oversight.
//! An honest simulation of non-rigid motion — `FAR` meaning `d > δ`, a
//! nondeterministic `BEGIN_MOVE`, and an exact `END_MOVE` — certifies *nothing*:
//! measured, 0 of the 7 three-colour solutions, and neither `Reg3` nor `Reg4`.
//! The lethal cycle is both robots `FAR`, each `ToOther`, each landing short and
//! still `FAR`.  Under a fixed `δ > 0` that cannot repeat for ever, because the
//! distance drops by at least `δ` each time — but that is a well-founded
//! measure which a finite state space does not carry.  `end_move(FAR,·) = NEAR`
//! in `Robots.pml` is exactly that progress argument hard-coded as a single
//! step; it is not a simulation step.  Recovering non-rigidity needs a ranking
//! in the acceptance condition, not a state bit.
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
//!
//! The pre-filters keep `fast_check`'s own deterministic `end_move` and its
//! three position classes, and that is deliberate.  At an FSYNC or SSYNC round
//! boundary both pendings are STAY and no robot is ever in flight at a Look, so
//! `sp = (pos == SAME)` is exact there and every nondeterministic cell of
//! `em_spec` — all of which involve MISS — is unreachable.  The two defects
//! repaired above cannot be exercised by a synchronous round, so the filters
//! are left exactly as they were rather than re-derived.
//!
//! # `differential`
//!
//! The extra subcommand is the test that should have existed all along.  It
//! runs sampled algorithms against sampled executions of the *exact* model —
//! exact rational positions, five events per cycle, in-flight observation — and
//! checks the simulation obligation directly: carry the set of abstract states
//! compatible with the exact state, step both sides together, and report the
//! first event whose abstract successor set empties.  That tests the simulation
//! relation rather than the verdicts, which is what let the defect survive.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;

use clap::{Parser, Subcommand, ValueEnum};

use synth_lights::algorithm::{Action, Algorithm, Guard};
use synth_lights::common::{Color, Distance, Move};
use synth_lights::{promela, ModelKind};

// --------------------------------------------------------------------- model

const SAME: u32 = 0;
/// "apart" — the only non-SAME class of the asynchronous state space.  Named
/// `NEAR` for continuity with `fast_check` and `Robots.pml`.
const NEAR: u32 = 1;
/// `FAR` survives only inside the FSYNC/SSYNC pre-filters, which keep
/// `fast_check`'s own three-class round abstraction.  The asynchronous checker
/// never produces it: see *Rigidity* in the module documentation.
const FAR: u32 = 2;
/// Number of position classes of the asynchronous state space: `SAME`, `NEAR`.
const NPOS: usize = 2;

// Phases of a Look-Compute-Move cycle; the value is the *next* step the robot
// will execute, exactly like `phase[]` in the Promela schedulers.
const P_LOOK: u32 = 0;
const P_BCOMP: u32 = 1;
const P_ECOMP: u32 = 2;
const P_BMOVE: u32 = 3;
const P_EMOVE: u32 = 4;

/// Largest palette the checker supports.
const MAXCOLORS: usize = 8;
/// Successor-buffer bound, *derived* rather than guessed — a fixed buffer
/// silently overrun by new branching is a defect class this project has shipped
/// once before.  Per activated robot:
///
/// * a Look with the other robot **not** in flight offers one successor per
///   readable colour: at most `n ≤ MAXCOLORS`;
/// * a Look with the other robot in flight offers at most `4`: the colour is
///   then unique, because `phase_o = eCompute` (which widens the readable set)
///   and `phase_o = eMove` (which is what "in flight" means) are disjoint, and
///   the clause offers one co-located successor plus at most three apart ones;
/// * an `END_MOVE` offers at most `3` (the widest cell of `em_spec`);
/// * every other event offers exactly `1`.
///
/// So a robot contributes at most `max(n, 4)` and a configuration at most
/// twice that, which is this constant.  The bound is loose: the two robots
/// cannot both be at a Look with the other in flight, so the true worst case is
/// `max(n + 1, 7)` — a Look-in-flight (4) beside the `END_MOVE` it is watching
/// (3).  `succs` asserts the bound, and
/// `tests::successor_bound_holds_on_the_reachable_graph` checks it against real
/// graphs.  Measured maximum over the three-colour batteries: 6.
const MAXSUCC: usize = 2 * if MAXCOLORS > 4 { MAXCOLORS } else { 4 };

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
///
/// **Used only by the FSYNC/SSYNC pre-filters.**  It is deterministic and, as
/// the module documentation explains, that is a defect in the asynchronous
/// setting but not at a synchronous round boundary, where both pendings are
/// STAY and no robot is ever in flight.  The asynchronous checker uses
/// `em_spec` instead.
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

/// Effect of `END_MOVE` in the **exact** model, abstracted: the new position
/// class, and every pending the *other* robot may then have.  `p != M_STAY`,
/// and `pos`/`op` come from a normalised state (so `pos == SAME` implies
/// `p == M_MISS` and `op ∈ {M_STAY, M_MISS}`).
///
/// Writing `τ` for the effective target, the lander sets `pos_i ← τ_i` and
/// leaves `τ_i` alone.  Hence the new class is `SAME` **iff** `pend_i = OTHER`,
/// which is exact — including from `MISS`, since `τ_i ∉ {pos_i, pos_o, mid}`
/// forces `τ_i ≠ pos_o`.  For the other robot the three named points become
/// `(pos_o, τ_i, ½(pos_o + τ_i))` and its pending has to be re-read against
/// them.  Each deterministic row below is proved by excluded middle on `τ_o`;
/// for instance `op = HALF, p = MISS` gives `MISS`, because `τ_o = τ_i` would
/// need `τ_i = mid` and `τ_o = ½(pos_o + τ_i)` would need `τ_i = pos_i`, both
/// excluded by `p = MISS`.
///
/// Three cells are genuinely undecidable in this vocabulary, and there the
/// abstraction must branch — that is defect (2).  `end_move` above implements
/// the single cell `HALF/HALF → OTHER` and sends every other case to `MISS`.
///
/// `STAY` is always exact and always preserved: `pend_o = STAY` means
/// `τ_o = pos_o`, and neither side of that equation moves.
///
/// Returns `(new class, [possible pendings of the other robot], how many)`.
#[inline(always)]
fn em_spec(pos: u32, p: u32, op: u32) -> (u32, [u32; 3], usize) {
    // The lander's new class.  `pend_i = OTHER` lands it exactly on the other
    // robot; anything else cannot (MISS excludes `τ_i = pos_o` by definition,
    // HALF needs the two to be apart, and at SAME the only non-STAY value is
    // MISS, which must leave the common point).
    let npos = if pos != SAME && p == M_OTHER { SAME } else { NEAR };
    // `STAY` is invariant: it says `τ_o = pos_o`, and neither side moves.
    if op == M_STAY {
        return (npos, [M_STAY, 0, 0], 1);
    }
    let (b, k): ([u32; 3], usize) = match (pos, p, op) {
        // Leaving a common point.  `τ_o` may be anywhere relative to the new
        // pair except `pos_o`, which is STAY and already handled.
        (SAME, _, _) => ([M_OTHER, M_HALF, M_MISS], 3),

        // Landing ON the other robot: the two now coincide, so all three of its
        // named points collapse onto `pos_o`.  `τ_o = pos_o` is STAY, excluded.
        (_, M_OTHER, _) => ([M_MISS, 0, 0], 1),

        // Landing on the midpoint.
        //   `τ_o = mid` is exactly the lander's new position: ToOther.
        (_, M_HALF, M_HALF) => ([M_OTHER, 0, 0], 1),
        //   `τ_o = pos_i` is neither `pos_o`, nor `mid`, nor the new midpoint
        //   `¾pos_o + ¼pos_i`: MISS, exactly.
        (_, M_HALF, M_OTHER) => ([M_MISS, 0, 0], 1),
        //   `τ_o` unnameable: it may be the new midpoint, but it cannot be the
        //   lander's new position, which is the old midpoint.
        (_, M_HALF, _) => ([M_HALF, M_MISS, 0], 2),

        // Landing somewhere unnameable.
        //   `τ_o = mid` of the OLD pair is neither the new midpoint (that needs
        //   `τ_i = pos_i`) nor `τ_i` (that needs `τ_i = mid`): MISS, exactly.
        (_, _, M_HALF) => ([M_MISS, 0, 0], 1),
        //   `τ_o = pos_i ≠ τ_i`, so not ToOther; it may be the new midpoint.
        (_, _, M_OTHER) => ([M_HALF, M_MISS, 0], 2),
        //   both targets unnameable: nothing is decided.
        _ => ([M_OTHER, M_HALF, M_MISS], 3),
    };
    (npos, b, k)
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
        let nstates = NPOS * rmul * rmul;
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

    /// Encode, **normalising**.  At `SAME` the three points `pos_i`, `pos_o`
    /// and the midpoint are one and the same, so `STAY`, `ToOther` and `ToHalf`
    /// all say "my target is the common point" and must be one abstract value.
    /// Collapsing them here is what makes `GATHERED ⟺ SAME ∧ both STAY` exact
    /// and maximal, and what makes `in_flight ⟺ eMove ∧ pend ≠ STAY` exact.
    /// It is also why the corrected graph is *smaller* than the broken one.
    ///
    /// Every state the checker ever holds is built through this function, so
    /// the normal form is an invariant that `succs` and `em_spec` may assume.
    #[inline(always)]
    fn enc(&self, pos: u32, ra: u32, rb: u32) -> u32 {
        debug_assert!((pos as usize) < NPOS, "FAR is not a class of this model");
        let norm = |r: u32| if r % 4 == M_MISS { r } else { r - (r % 4) };
        let (ra, rb) = if pos == SAME { (norm(ra), norm(rb)) } else { (ra, rb) };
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
    /// This is the corrected transition relation; see the module documentation
    /// for what was wrong with `fast_check`'s and why.  The obligation it
    /// discharges is simulation: for every exact configuration `c` abstracted
    /// by `s` and every exact step `c →ⁱ c'`, some `s' ∈ succs(s)` with label
    /// `i` abstracts `c'`.  Extra successors are free; missing ones turn a PASS
    /// into a non-theorem.
    fn succs(&self, a: &Algo, s: u32, out_s: &mut [u32; MAXSUCC], out_l: &mut [u8; MAXSUCC]) -> usize {
        let (pos, ra, rb) = self.dec(s);
        // GATHERED, and exactly so: states are normalised, so at `SAME` a
        // pending is STAY iff it is not MISS, and STAY there says "my target is
        // the point we both stand on".  Both robots will therefore stay put for
        // ever; the Promela schedulers leave their loop, so no successor.
        if pos == SAME && self.pend(ra) != M_MISS && self.pend(rb) != M_MISS {
            debug_assert!(self.pend(ra) == M_STAY && self.pend(rb) == M_STAY);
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
                    // Exact, because states are normalised: `pend_o != STAY` at
                    // `eMove` says the other robot's target differs from its
                    // position, i.e. it is somewhere strictly inside a flight.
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
                    // A Look reads one point `p` of the other robot, and that
                    // single `p` decides BOTH which rule fires (`p == pos_i`)
                    // and where the move goes.  Keeping the two together is the
                    // whole repair.
                    //
                    // `other_computing` (which widens `seen`) and
                    // `other_moving` (eMove) are mutually exclusive phases, so
                    // the in-flight branch below always has `nseen == 1`: it
                    // contributes at most 4 successors, not 4 per colour.
                    for &c in seen.iter().take(nseen) {
                        if !other_moving {
                            // The other robot is at a point, so `p = pos_o` is
                            // forced and `p == pos_i` iff the class is SAME.
                            // Rule, colour and destination are all determined:
                            // this step is exact.
                            let (nc, mv) = a.get(sp, mycol, c);
                            let p = if sp || mv == M_STAY { M_STAY } else { mv };
                            push(mk(self.n, P_BCOMP, mycol, nc, p), ot, pos, &mut k);
                            continue;
                        }
                        // In flight: `p` ranges over the segment from `pos_o` to
                        // the other's target, and whether `pos_i` lies on that
                        // segment is NOT a function of the abstract state.  Both
                        // rules are therefore live, in every position class.
                        //
                        // (a) the Look catches it at the looker's own position.
                        //     Then the co-located rule fires and all three moves
                        //     compute `pos_i`, so the pending is STAY whatever
                        //     the rule says.  Excluded only when the robots are
                        //     apart and the other is heading for the midpoint,
                        //     since the segment `[pos_o, mid]` misses `pos_i`.
                        if sp || self.pend(ot) != M_HALF {
                            let (nc, _) = a.get(true, mycol, c);
                            push(mk(self.n, P_BCOMP, mycol, nc, M_STAY), ot, pos, &mut k);
                        }
                        // (b) it is caught anywhere else: the apart rule fires.
                        let (nc, mv) = a.get(false, mycol, c);
                        if mv == M_STAY {
                            push(mk(self.n, P_BCOMP, mycol, nc, M_STAY), ot, pos, &mut k);
                        } else {
                            // Every destination class is concretely reachable,
                            // and collapsing them to MISS — which is what
                            // `fast_check` does — is defect (2).  For ToOther:
                            // `p = pos_o` gives OTHER, `p = mid` gives HALF, any
                            // other point of the flight gives MISS.  For ToHalf:
                            // `p = pos_o` gives HALF, `p = 2·pos_o − pos_i`
                            // gives OTHER, else MISS — and that reflection lies
                            // on the far side of `pos_o`, so it is on the flight
                            // path only when the other's target is unnameable.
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
                // END_MOVE.
                _ => {
                    let p = self.pend(me);
                    let me2 = mk(self.n, P_LOOK, self.color(me), self.ncol(me), M_STAY);
                    if p == M_STAY {
                        // the robot was already standing on its target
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
        // The buffer bound is derived, not guessed; see `MAXSUCC`.  (`push`
        // would index out of bounds and panic rather than corrupt memory, but
        // an overrun must be a bug report, not a crash.)
        debug_assert!(k <= MAXSUCC, "successor buffer overrun: {k} > {MAXSUCC}");
        k
    }

    /// Initial configurations: both robots at a Look with STAY pending, every
    /// colour pair, either position class.  A superset of the model's own
    /// initial set, which also forbids `SAME`.
    /// `fast_check`'s transition relation, kept verbatim as a **negative
    /// control** for the differential.  A differential that reports no
    /// unmatched transition is a silence, not a result, until it is shown to
    /// catch a relation known to be wrong; this is that relation.  Nothing on
    /// the checking path calls it.
    ///
    /// Two differences from `succs`, both of them restrictions: the rule is
    /// chosen by the position class rather than by the observed point, and a
    /// move computed while the other robot is in flight is forced to `MISS`;
    /// and `END_MOVE` is the deterministic `end_move`.  `FAR` is still absent,
    /// so this is `fast_check` with the one correction that cannot be blamed
    /// for the unsoundness.
    fn succs_legacy(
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

    fn init_states(&self, a: &Algo) -> Vec<u32> {
        let mut inits = Vec::new();
        for pos in [SAME, NEAR] {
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
        let posn = ["SAME", "APART"][pos as usize];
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

// ------------------------------------------- differential against the exact model
//
// The test that should have existed all along.  Verdict-level agreement between
// two checkers cannot see a missing abstract transition: a restriction of the
// adversary only ever turns `fail` into `PASS`, and a PASS is believed.  So test
// the simulation relation itself.
//
// For a sampled algorithm, replay a random execution of the EXACT model —
// rational positions, five events per Look-Compute-Move cycle, observation of a
// robot anywhere along its flight — while carrying the SET of abstract states
// compatible with the exact configuration.  Step both sides together.  If that
// set ever empties, some exact transition has no abstract counterpart and PASS
// has stopped being a proof.
//
// The compatibility relation is deliberately generous (MISS is compatible with
// any destination), so an empty set is a certain missing transition and not an
// artefact of a tight relation.

/// Exact rational.  `d > 0`, always in lowest terms.  Numerator and denominator
/// are capped so that the cross-multiplications below cannot overflow `i128`;
/// a walk that would exceed the cap is truncated and counted, never silently
/// wrapped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Q {
    n: i128,
    d: i128,
}

/// `2^60`: cross products stay below `2^121`, comfortably inside `i128`.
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
    /// `self * p / q`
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
    /// `P_LOOK` .. `P_EMOVE`, the same encoding as the abstraction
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

/// `CONSISTENCY` in `Robots.pml`: a Look during someone else's write may read
/// either colour (regular) or any colour at all (safe).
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

impl Checker {
    /// Is the abstract state `s` a legal abstraction of the exact state `rs`?
    fn compat(&self, rs: &[ExactR; 2], s: u32) -> bool {
        let (pos, ra, rb) = self.dec(s);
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

/// One exact event of robot `i`, with every adversary choice drawn at random.
/// Returns the activation label, or `None` if the rationals outgrew `Q`'s cap
/// (the walk is then truncated, not wrapped).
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
                // Every point that the abstraction can name, plus generic ones.
                // The named points are what make the hard cases reachable: the
                // midpoint of the pair turns a ToOther into a ToHalf, and the
                // reflection `2·pos_o − pos_i` turns a ToHalf into a ToOther.
                let span = hi.sub(lo)?;
                let mut cand = [lo; 12];
                let mut k = 0usize;
                let r = 1 + xorshift(rng) % 7;
                for q in [
                    Some(lo),
                    Some(hi),
                    lo.mid(hi),
                    me.pos.mid(other.pos),
                    other.pos.scale(2, 1).and_then(|x| x.sub(me.pos)),
                    Some(me.pos),
                    span.scale(1, 4).and_then(|x| lo.add(x)),
                    span.scale(3, 4).and_then(|x| lo.add(x)),
                    span.scale(r as i128, 8).and_then(|x| lo.add(x)),
                ]
                .into_iter()
                .flatten()
                {
                    if lo.le(q) && q.le(hi) {
                        cand[k] = q;
                        k += 1;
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

/// The tightest abstract pending for an exact robot: `STAY` if its target is
/// its own position, `OTHER` if it is the other's, `HALF` if it is the
/// midpoint, `MISS` otherwise.  (At `SAME` the first three coincide and `STAY`
/// is returned, which is the normal form `enc` imposes.)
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

/// Did the replayed executions actually REACH the situations the repair is
/// about?  Without this the differential's zero is a silence: an execution that
/// never catches a robot in flight, and never completes a move the abstraction
/// cannot resolve, agrees with any relation whatsoever.
#[derive(Default, Clone, Copy)]
struct Coverage {
    /// Looks taken while the other robot was in flight
    look_inflight: u64,
    /// ... of those, the ones defect (1) gets wrong in each direction:
    /// the other seen AT the looker's position while the two are APART,
    look_colocated_while_apart: u64,
    /// and seen AWAY from it while the two are TOGETHER.
    look_apart_rule_while_same: u64,
    /// completing moves
    end_moves: u64,
    /// ... of those, the four cells where the vocabulary cannot decide the
    /// other robot's new pending, in the order of the END_MOVE table:
    /// (SAME,MISS,*), (APART,HALF,MISS), (APART,MISS,OTHER), (APART,MISS,MISS)
    em_branch: [u64; 4],
    /// completing moves that separated two robots standing on the same point
    /// -- impossible in `fast_check`, whose `end_move` cannot leave SAME
    em_left_same: u64,
    /// completing moves that joined them from a MISS pending -- also impossible
    /// in `fast_check`, whose `end_move` reaches SAME only from ToOther
    em_reached_same: u64,
}

/// Outcome of a differential run.
#[derive(Default, Clone, Copy)]
struct DiffStats {
    algorithms: u64,
    walks: u64,
    events: u64,
    /// walks that reached rendezvous
    gathered: u64,
    /// walks cut short because the rationals outgrew the cap
    truncated: u64,
    /// walks whose exact initial state had no abstract counterpart
    no_init: u64,
    /// EXACT TRANSITIONS WITH NO ABSTRACT COUNTERPART -- must be zero
    unmatched: u64,
    /// an abstract state with no successors while the exact state is not
    /// gathered -- must be zero
    false_terminal: u64,
    max_succ: usize,
    max_set: usize,
    cov: Coverage,
}

/// Replay `walks` random exact executions of `a` against the abstraction.
/// `report` receives a description of the first unmatched transition, if any.
#[allow(clippy::too_many_arguments)]
fn differential_one(
    ck: &Checker,
    a: &Algo,
    light: Light,
    walks: usize,
    events: usize,
    legacy: bool,
    rng: &mut u64,
    st: &mut DiffStats,
    report: &mut Option<String>,
) {
    // `legacy` selects the defective relation: the differential's negative
    // control.  See `Checker::succs_legacy`.
    let succs = |s: u32, sb: &mut [u32; MAXSUCC], lb: &mut [u8; MAXSUCC]| {
        if legacy {
            ck.succs_legacy(a, s, sb, lb)
        } else {
            ck.succs(a, s, sb, lb)
        }
    };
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
                if succs(s, &mut sbuf, &mut lbuf) == 0 {
                    st.false_terminal += 1;
                    if report.is_none() {
                        *report = Some(format!(
                            "abstract state {} is terminal but the robots are not gathered",
                            ck.show(s)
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
                let k = succs(s, &mut sbuf, &mut lbuf);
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
            "x={:>8} {col:<8} {ph:<9} target={}/{}",
            format!("{}/{}", r.pos.n, r.pos.d),
            t.n,
            t.d
        )
    };
    format!("A: {}\n            B: {}", one(&rs[0]), one(&rs[1]))
}

/// Why this abstract state is not a legal abstraction of that exact state.
fn why(ck: &Checker, rs: &[ExactR; 2], s: u32) -> String {
    let (pos, ra, rb) = ck.dec(s);
    if (pos == SAME) != (rs[0].pos == rs[1].pos) {
        return if pos == SAME {
            "position class SAME but the robots are apart".into()
        } else {
            "position class apart but the robots coincide".into()
        };
    }
    let names = ["-", "ToHalf", "ToOther", "MISS"];
    for (i, &packed) in [ra, rb].iter().enumerate() {
        let nm = ["A", "B"][i];
        let (me, other) = (&rs[i], &rs[1 - i]);
        if ck.phase(packed) != me.phase {
            return format!("{nm} phase mismatch");
        }
        if ck.color(packed) != me.col || ck.ncol(packed) != me.ncol {
            return format!("{nm} colour mismatch");
        }
        let m = pend_mask(me, other);
        let p = ck.pend(packed);
        if m & (1 << p) == 0 {
            let ok: Vec<&str> = (0..4).filter(|q| m & (1 << q) != 0).map(|q| names[q as usize]).collect();
            let t = me.target();
            return format!(
                "{nm} pending {} but the exact target is {}/{} with x_{nm}={}/{}, x_other={}/{} (compatible: {})",
                names[p as usize], t.n, t.d, me.pos.n, me.pos.d, other.pos.n, other.pos.d,
                ok.join(", ")
            );
        }
    }
    "?".into()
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
    let mut out = String::new();
    out.push_str(&format!("\n=== exact transition with no abstract counterpart ===\n"));
    out.push_str(&format!("algorithm   : {}\n", a.code()));
    out.push_str(&format!(
        "event       : robot {} {}\n",
        actor,
        ["Look", "bCompute", "eCompute", "bMove", "eMove"][before[actor].phase as usize]
    ));
    out.push_str(&format!("exact before: {}\n", show_exact(before)));
    out.push_str(&format!("exact after : {}\n", show_exact(after)));
    out.push_str(&format!("compatible abstract states before: {}\n", before_set.len()));
    for &s in before_set {
        out.push_str(&format!("    {}\n", ck.show(s)));
    }
    out.push_str(&format!(
        "their successors for that actor: {} -- none compatible:\n",
        cand.len()
    ));
    for &s in cand {
        out.push_str(&format!("    {}\n", ck.show(s)));
        out.push_str(&format!("        rejected: {}\n", why(ck, after, s)));
    }
    out
}

/// Sample algorithms and run the differential on each.
#[allow(clippy::too_many_arguments)]
fn differential(
    kind: ModelKind,
    n: u32,
    class_l: bool,
    light: Light,
    algorithms: u64,
    walks: usize,
    events: usize,
    legacy: bool,
    seed: u64,
) -> DiffStats {
    let nrules = Algo::nrules(kind, n, class_l);
    let nact = 3 * n;
    let ck = Checker::new(n, light);
    let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut digits = vec![0u32; nrules];
    let mut st = DiffStats::default();
    let mut report: Option<String> = None;
    for _ in 0..algorithms {
        for d in digits.iter_mut() {
            *d = (xorshift(&mut rng) % nact as u64) as u32;
        }
        let a = Algo::from_digits(kind, n, class_l, &digits);
        differential_one(&ck, &a, light, walks, events, legacy, &mut rng, &mut st, &mut report);
    }
    if let Some(r) = report {
        println!("{r}");
    }
    st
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
    /// Decide the algorithms whose code strings are listed on stdin, one per
    /// line, printing `PASS <code>` or `fail <code>`.  Same interface as
    /// `lasso_check list`, so the two can be compared on a population.
    List,
    /// Test the SIMULATION RELATION against the exact model: replay random
    /// exact executions of random algorithms and report any exact transition
    /// the abstraction cannot match.  A single unmatched transition means PASS
    /// is not a proof.
    Differential {
        /// Number of algorithms to draw
        #[clap(long, default_value = "2000")]
        algorithms: u64,
        /// Exact executions per algorithm
        #[clap(long, default_value = "10")]
        walks: usize,
        /// Maximum events per execution
        #[clap(long, default_value = "120")]
        events: usize,
        /// Seed
        #[clap(long, default_value = "1")]
        seed: u64,
        /// Run against the DEFECTIVE relation of `fast_check` instead.  This is
        /// the differential's negative control: it must report unmatched
        /// transitions, or the differential is not testing anything.
        #[clap(long)]
        legacy: bool,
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
        Command::List => {
            use std::io::BufRead;
            let mut ck = Checker::new(n, cli.light);
            let stdin = std::io::stdin();
            for line in stdin.lock().lines() {
                let line = line?;
                let code = line.trim();
                if code.is_empty() || code.starts_with('#') {
                    continue;
                }
                let a = Algo::parse(cli.category, n, cli.class_L, code)?;
                println!("{} {}", if ck.check(&a) { "PASS" } else { "fail" }, a.code());
            }
        }
        Command::Differential { algorithms, walks, events, seed, legacy } => {
            eprintln!(
                "model {:?} {} colors{} | lights {:?} | {} algorithms x {} walks x <= {} events \
                 | seed {}",
                cli.category,
                n,
                if cli.class_L { " class L" } else { "" },
                cli.light,
                algorithms,
                walks,
                events,
                seed
            );
            if legacy {
                eprintln!("NEGATIVE CONTROL: running against `fast_check`'s defective relation");
            }
            let st = differential(
                cli.category, n, cli.class_L, cli.light, algorithms, walks, events, legacy, seed,
            );
            println!("algorithms drawn       : {}", st.algorithms);
            println!("exact executions       : {}", st.walks);
            println!("exact events replayed  : {}", st.events);
            println!("  reached rendezvous   : {}", st.gathered);
            println!("  truncated (overflow) : {}", st.truncated);
            println!("  no abstract initial  : {}", st.no_init);
            let c = st.cov;
            println!("coverage -- Looks taken with the other robot in flight : {}", c.look_inflight);
            println!("  seen AT the looker's position while apart           : {}", c.look_colocated_while_apart);
            println!("  seen AWAY from it while together                    : {}", c.look_apart_rule_while_same);
            println!("coverage -- completing moves                          : {}", c.end_moves);
            println!(
                "  in the four undecidable END_MOVE cells              : {} / {} / {} / {}",
                c.em_branch[0], c.em_branch[1], c.em_branch[2], c.em_branch[3]
            );
            println!("  that separated two robots standing together        : {}", c.em_left_same);
            println!("  that joined them                                   : {}", c.em_reached_same);
            println!("max successors seen    : {} (bound {})", st.max_succ, MAXSUCC);
            println!("max compatible set     : {}", st.max_set);
            println!("UNMATCHED TRANSITIONS  : {}", st.unmatched);
            println!("FALSE TERMINALS        : {}", st.false_terminal);
            println!(
                "verdict                : {}",
                match (legacy, st.unmatched == 0 && st.false_terminal == 0 && st.no_init == 0) {
                    (false, true) => "the abstraction simulated every exact transition replayed",
                    (false, false) => "SIMULATION BROKEN -- PASS IS NOT A PROOF",
                    (true, false) => "negative control: the defective relation was caught, as it must be",
                    (true, true) => "NEGATIVE CONTROL FAILED -- the differential cannot see the known defect",
                }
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

    /// The reference points below were confirmed against SPIN itself
    /// (`model_check_algo`) for `fast_check`.  Note what that does and does not
    /// buy here: SPIN runs `src/promela/Robots.pml`, which carries the same two
    /// defects this binary repairs, so agreement attests that the Rust
    /// reproduces the Promela and nothing more.  These algorithms are immune to
    /// the repair — every one of them is class L, where the apart and
    /// co-located rules are literally the same table entry — which is why the
    /// verdicts are expected to be unchanged, and are.  `Robots.pml` still needs
    /// repairing in step, and the validation battery re-run against it.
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


    // ------------------------------------------------- the corrected relation

    /// The seven three-colour class-L solutions, and `Reg4`/`Reg6`.  These are
    /// class L: the apart and co-located rules are the same table entry, so the
    /// repair provably cannot touch them, and a repair that breaks them is
    /// wrong.  They are the ground truth in the PASS direction.
    #[test]
    fn the_seven_and_the_published_algorithms_still_pass() {
        const SEVEN: [&str; 7] = [
            "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_H1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_O1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_O0_S0_S1_S2_O1_S1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_H1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_O1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_S0_S0_O1_S2_O1_S1_S2_H0",
            "00_01_02_10_11_12_20_21_22__S1_S2_S0_S1_H2_H0_O2_S2_S0",
        ];
        for (i, code) in SEVEN.iter().enumerate() {
            assert!(check(code, 3, true, Light::Regular), "solution #{} regressed", i + 1);
        }
        let reg6 = "00_01_02_03_04_05_10_11_12_13_14_15_20_21_22_23_24_25_\
                    30_31_32_33_34_35_40_41_42_43_44_45_50_51_52_53_54_55__\
                    H1_S0_O0_S0_S0_S0_S2_S2_S2_S2_S2_S2_S2_S2_S3_S2_O2_S2_\
                    S4_S4_S4_S4_S4_S4_O4_S4_S4_S4_S5_S4_S0_S0_S0_S0_S0_S0";
        assert!(check(reg6, 6, true, Light::Regular), "Reg6 regressed");
    }

    /// The six three-colour distance-aware algorithms that `fast_check`
    /// certifies PASS and that `lasso_check` refutes, its refutations validated
    /// independently by `scripts/check_certificate_n.py`.  Every one of them
    /// needs a co-located Look taken while the robots stand at different points,
    /// which is the transition `fast_check` does not offer.  They must fail.
    #[test]
    fn the_unsound_witnesses_are_refuted() {
        const GUARDS: &str = "00s_01s_02s_10s_11s_12s_20s_21s_22s_\
                              00d_01d_02d_10d_11d_12d_20d_21d_22d__";
        const ACTIONS: [&str; 6] = [
            "H0_H0_S1_S2_O1_S0_H2_H0_O2_S1_O0_O0_S1_H2_O0_S2_S2_H0",
            "O0_H0_S1_O1_O0_H1_S1_H2_O2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
            "S0_O0_S1_H1_H1_S0_H2_H0_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
            "S0_S0_S1_S1_S0_S1_S1_S2_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
            "S2_H0_S1_S1_H1_H0_S2_S0_S2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
            "S2_O0_S1_H1_S1_S1_S2_O0_H2_S1_S0_O0_O1_H2_O0_S2_S2_H0",
        ];
        for (i, act) in ACTIONS.iter().enumerate() {
            let code = format!("{GUARDS}{act}");
            assert!(
                !check(&code, 3, false, Light::Regular),
                "witness #{} is still certified -- PASS is not a proof",
                i
            );
        }
    }

    /// Nothing else is a theorem until this is.  Replay exact executions of
    /// random algorithms against the abstraction and demand that every exact
    /// transition have an abstract counterpart.
    ///
    /// The assertions on `Coverage` are the point: a run that never catches a
    /// robot in flight, and never completes a move the vocabulary cannot
    /// resolve, would agree with any relation at all, so a zero without
    /// coverage is a silence rather than a result.
    #[test]
    fn differential_against_the_exact_model() {
        for (light, class_l) in [
            (Light::Regular, false),
            (Light::Regular, true),
            (Light::Atomic, false),
            (Light::Safe, false),
        ] {
            let st = differential(
                ModelKind::Full, 3, class_l, light, 200, 6, 120, false, 7,
            );
            assert_eq!(st.unmatched, 0, "{light:?}: an exact transition has no abstract counterpart");
            assert_eq!(st.false_terminal, 0, "{light:?}: an abstract state is terminal while the robots are apart");
            assert_eq!(st.no_init, 0, "{light:?}: an exact initial state has no abstraction");
            assert_eq!(st.truncated, 0, "{light:?}: the exact rationals outgrew their cap");
            assert!(st.max_succ <= MAXSUCC, "{light:?}: successor buffer bound violated");
            let c = st.cov;
            assert!(c.look_colocated_while_apart > 0, "{light:?}: never observed the other robot at the looker's own position while apart");
            assert!(c.look_apart_rule_while_same > 0, "{light:?}: never observed it away from that position while together");
            assert!(c.em_left_same > 0, "{light:?}: no completing move ever separated two co-located robots");
            assert!(c.em_reached_same > 0, "{light:?}: no completing move ever joined the robots");
            for (j, &n) in c.em_branch.iter().enumerate() {
                assert!(n > 0, "{light:?}: undecidable END_MOVE cell {j} never reached");
            }
        }
    }

    /// And the differential's negative control: run it against `fast_check`'s
    /// own relation, which is known to be wrong, and demand that it says so.
    /// Without this the test above cannot distinguish a correct abstraction
    /// from a differential that is not looking.
    #[test]
    fn differential_catches_the_known_defect() {
        let st = differential(ModelKind::Full, 3, false, Light::Regular, 200, 6, 120, true, 7);
        assert!(
            st.unmatched > 0,
            "the differential did not catch the relation it was built to catch"
        );
    }

    /// The successor buffer is sized by a derivation, not by a guess; check the
    /// derivation against the reachable graph rather than trusting it.  (The
    /// `debug_assert` in `succs` covers debug builds; this covers release.)
    #[test]
    fn successor_bound_holds_on_the_reachable_graph() {
        let codes: [(&str, u32, bool, Light); 3] = [
            ("00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0", 3, true, Light::Regular),
            ("00_01_02_10_11_12_20_21_22__H1_O2_S0_S1_S2_O1_O2_S2_S0", 3, true, Light::Safe),
            (
                "00s_01s_02s_10s_11s_12s_20s_21s_22s_00d_01d_02d_10d_11d_12d_20d_21d_22d__\
                 H0_H0_S1_S2_O1_S0_H2_H0_O2_S1_O0_O0_S1_H2_O0_S2_S2_H0",
                3, false, Light::Regular,
            ),
        ];
        let mut worst = 0usize;
        for (code, n, class_l, light) in codes {
            let a = Algo::parse(ModelKind::Full, n, class_l, code).unwrap();
            let ck = Checker::new(n, light);
            let (mut sbuf, mut lbuf) = ([0u32; MAXSUCC], [0u8; MAXSUCC]);
            let mut seen: std::collections::HashSet<u32> = Default::default();
            let mut queue: Vec<u32> = ck.init_states(&a);
            seen.extend(queue.iter().copied());
            while let Some(s) = queue.pop() {
                let k = ck.succs(&a, s, &mut sbuf, &mut lbuf);
                assert!(k <= MAXSUCC, "successor buffer overrun: {k} > {MAXSUCC}");
                worst = worst.max(k);
                for &w in sbuf.iter().take(k) {
                    if seen.insert(w) {
                        queue.push(w);
                    }
                }
            }
        }
        // the derivation allows 2*max(n,4); nothing reaches it
        assert!(worst <= MAXSUCC, "{worst}");
    }

    /// Every state the checker holds is normalised, which is what makes
    /// `GATHERED` and `in_flight` exact.  Check the invariant on a reachable
    /// graph rather than assuming it.
    #[test]
    fn states_are_normalised_and_far_is_gone() {
        let a = Algo::parse(
            ModelKind::Full, 3, false,
            "00s_01s_02s_10s_11s_12s_20s_21s_22s_00d_01d_02d_10d_11d_12d_20d_21d_22d__\
             H0_H0_S1_S2_O1_S0_H2_H0_O2_S1_O0_O0_S1_H2_O0_S2_S2_H0",
        )
        .unwrap();
        let ck = Checker::new(3, Light::Regular);
        let (mut sbuf, mut lbuf) = ([0u32; MAXSUCC], [0u8; MAXSUCC]);
        let mut seen: std::collections::HashSet<u32> = Default::default();
        let mut queue: Vec<u32> = ck.init_states(&a);
        seen.extend(queue.iter().copied());
        while let Some(s) = queue.pop() {
            let (pos, ra, rb) = ck.dec(s);
            assert!(pos == SAME || pos == NEAR, "FAR is reachable");
            if pos == SAME {
                for r in [ra, rb] {
                    assert!(
                        ck.pend(r) == M_STAY || ck.pend(r) == M_MISS,
                        "un-normalised pending at SAME: {}",
                        ck.show(s)
                    );
                }
            }
            let k = ck.succs(&a, s, &mut sbuf, &mut lbuf);
            for &w in sbuf.iter().take(k) {
                if seen.insert(w) {
                    queue.push(w);
                }
            }
        }
    }

    /// `em_spec` must be total and must agree with the table it documents.
    #[test]
    fn end_move_table_is_total() {
        for pos in [SAME, NEAR] {
            for p in [M_HALF, M_OTHER, M_MISS] {
                for op in [M_STAY, M_HALF, M_OTHER, M_MISS] {
                    // normalised states: at SAME the only non-STAY value is MISS
                    if pos == SAME && (p != M_MISS || (op != M_STAY && op != M_MISS)) {
                        continue;
                    }
                    let (npos, ops, k) = em_spec(pos, p, op);
                    assert!(k >= 1 && k <= 3, "{pos} {p} {op}: {k} outcomes");
                    assert!(npos == SAME || npos == NEAR);
                    assert_eq!(npos == SAME, pos != SAME && p == M_OTHER, "{pos} {p} {op}");
                    // STAY is preserved exactly, and arises only from STAY
                    assert_eq!(
                        ops[..k].contains(&M_STAY),
                        op == M_STAY,
                        "{pos} {p} {op}"
                    );
                    for i in 0..k {
                        for j in 0..i {
                            assert_ne!(ops[i], ops[j], "{pos} {p} {op}: duplicate outcome");
                        }
                    }
                }
            }
        }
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
