# Two colours never suffice: Lean formalisation

`RegularLights.no_two_colour_algorithm` (in `RegularLights/Main.lean`):

```lean
theorem no_two_colour_algorithm (δ : ℝ) (A : Algorithm) : ¬ SolvesRendezvous δ A
```

No two-colour algorithm solves rendezvous of two robots on the line in ASYNC
with regular lights, for every value of the non-rigid parameter `δ`. Here
`Algorithm` is **any** function. The proof is the one written up in
`paper/two-colour-impossibility.tex`. It replaces the earlier certificate proof,
which covered only the 1,679,616 rule-table algorithms with moves
`Stay`/`ToHalf`/`ToOther`.

The proof is complete. It depends on the three standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no
`native_decide`. It uses no certificate file and no search.

**Viglietta's class `ℒ`** is the special case in which a robot uses its lights
only: its next colour, and the fraction of the way it moves towards the other
robot, are functions of the two colours. Such an algorithm does not read its
frame. So for class `ℒ` the impossibility holds unchanged when each robot
keeps its unit, its orientation, or both: `RegularLights.no_classL_mirror` and
its corollaries, in `RegularLights/ClassL.lean`, which follow from
`no_mirror_of_frameFree` for every algorithm that does not read its frame.

Everything below about fixed units and fixed frames concerns algorithms
**outside** class `ℒ`, which read the distance or the side. *Three-move* means
that, on reading its own colour, a robot stays, heads for the midpoint or heads
for the other robot (`Stay`/`ToHalf`/`ToOther`); the choice among the three may
depend on more than the lights.

With **fixed units** each robot keeps its unit of length, so an algorithm can
react to the distances it measures. `RegularLights.no_rendezvous_threeMoves` (in
`RegularLights/Relay.lean`) proves the same impossibility for every algorithm
whose same-colour moves are `Stay`/`ToHalf`/`ToOther`, however the rule depends
on the measured distance, even when both robots share a known unit. For
arbitrary moves with fixed units there are partial results, and the general
case is open (see "Fixed units" below).

With a **fixed orientation** a robot can also read on which side it sees the
other robot. That extra bit does not help the three moves either:

- `no_mirror_of_side_only_threeMoves` (`RegularLights/OrientedSide.lean`): if the
  same-colour moves are `Stay`/`ToHalf`/`ToOther` and the rule reads the
  colours and the side, but not the distance, the algorithm fails, even when
  each robot keeps its unit and its orientation;
- `no_oriented_threeMoves` (`RegularLights/OrientedOnly.lean`): the three moves
  fail when each robot keeps its orientation and the adversary chooses the unit.

When the rule reads the side **and** the distance (fixed frames, the strongest
model), the three-move theorem is open, but a solution is now pinned down to
one shape. `no_mirror_of_no_trap` (`RegularLights/OrientedFlight.lean`): a
three-move algorithm fails with fixed frames unless, at arbitrarily small
distances, it has a *trap*:

- a coordinate `y` at which one colour flips in place while the other flips and
  heads for the midpoint (a *bad pair*);
- at `y / 2`, both colours flip and reach the other robot;
- between `0` and `y / 2`, both colours always flip.

In particular a three-move algorithm fails if it never stays
(`no_mirror_of_never_stay`), if it has no bad pair
(`no_mirror_of_no_bad_pair`), or if its moves read the side but not the
distance, whatever its colours read (`no_mirror_of_side_only_moves`). A
solution must have a whole side on which both colours flip near zero
(`threeMoves_mirror_flip_side`). See "Fixed frames" below.

## Build

```
cd lean
lake build          # Lean v4.28.0, Mathlib v4.28.0
```

`.lake/packages` is not tracked. `lake exe cache get` fetches a prebuilt Mathlib.

## What is modelled (`RegularLights/Model.lean`)

The model transcribes Section 2 of the note: robot states, the five events, the
regular-light colour reads, the in-flight position reads, non-rigid `BeginMove`,
`Gathered`, `Initial`, fair executions, and `SolvesRendezvous`. Positions are
in `ℝ`, not `ℚ`, because destinations are now arbitrary.

The only change is the algorithm. At a Look, the robot sees four things:

- its own colour;
- the colour it reads off the other robot;
- its own coordinate;
- the other robot's coordinate.

The two coordinates are expressed in a local frame `z ↦ s * z + t`, with
`s ≠ 0`. The algorithm returns the next colour and a destination in that same
frame. The adversary chooses the frame afresh at every Look, so each robot is
disoriented and has no consistent unit or orientation.

`Algorithm := Colour → Colour → ℝ → ℝ → Colour × ℝ` is unrestricted:

- no continuity, computability or symmetry is assumed;
- it can detect co-location;
- it can move anywhere when co-located.

**Modelling assumption:** frames are chosen per Look ("variable
disorientation"). With a unit fixed per robot, an algorithm can react to
distances measured in its own unit. `no_two_colour_algorithm` does **not**
cover that stronger class. The files `FixedUnit.lean`, `Zones.lean`,
`Uniform.lean`, `Chains.lean` and `Relay.lean` do, for every algorithm whose
same-colour moves are `Stay`/`ToHalf`/`ToOther`, and for other classes (below).
The files `Oriented.lean`, `OrientedZones.lean` and `OrientedRelay.lean` also
fix each robot's orientation. There the results are partial (see "Fixed
frames").

## Proof structure

| File | Content |
|---|---|
| `Run.lean` | Finite segments of events become one infinite execution. Requirements: a gather-free prefix into a set `I`, and from every configuration in `I` a gather-free round back into `I` in which both robots complete a cycle. The result is fair and never gathered. |
| `Basic.lean` | The *standard* Look: the adversary picks the frame with the looker at `0` and the other robot at `1`. The algorithm then acts like a table `(own, read) ↦ (colour, λ)`, heading for `own + λ·(seen − own)`. Only the same-colour entries `nc A κ` and `lam A κ` are ever used. |
| `Strategies.lean` | Four adversaries, each a parametric round checked symbolically, event by event. |
| `Main.lean` | Case analysis on `nc` and `lam`. |
| `FixedUnit.lean` | Fixed units: the model, unit Looks, and the adaptive adversary for algorithms without a halve-and-flip entry. |
| `Zones.lean` | Fixed units, arbitrary moves: keep-runs, one robot frozen in a flipping write window, and the "flip zone" theorems. |
| `Uniform.lean` | Fixed units: the in-flight livelock with unit Looks, and distance-independent same-colour entries. |
| `Chains.lean` | Fixed units: the endless simple run, the keep-and-halve chain, and what a three-move solution must look like. |
| `Relay.lean` | Fixed units: the relay in a flip zone, and the three-move theorem. |
| `Oriented.lean` | Fixed frames (unit and orientation): the model, mirror-image Looks, and the endless simple run. |
| `OrientedZones.lean` | Fixed frames: algorithms whose same-colour moves never reach the other robot. |
| `OrientedRelay.lean` | Fixed frames: the relay where every reading flips and moves, and what a three-move solution would have to look like. |
| `OrientedSteps.lean` | Fixed frames: macro-steps between idle configurations, the closed-set criterion, and a relay that stays on one side. |
| `OrientedFlight.lean` | Fixed frames: the adversary that keeps one robot in flight, the stay relay at a bad pair, and the theorem that a three-move solution needs a trap. |
| `OrientedSide.lean` | Fixed frames: the three moves when the rule reads the side but not the distance. A case analysis over 1296 tables, done by evaluation. |
| `OrientedOnly.lean` | Fixed orientation with free units: the model, and the three-move theorem. |
| `ClassL.lean` | Algorithms that do not read their frame, Viglietta's class `ℒ` among them: the main theorem holds for them whatever frames the robots keep. |

The case analysis in `Main.lean`:

| Case | Adversary | Gap per round |
|---|---|---|
| some colour kept, `nc κ = κ`, `lam κ ≠ 1` | sequential cycles | `(1-λ)²` |
| some colour kept, `lam κ = 1` | synchronous Looks | `-1` |
| both flip, no `lam = 1/2` | synchronous Looks | `1-2λ` |
| both flip, `lam h = 1/2`, `lam o = 1` (the Viglietta shape) | in-flight livelock (`proof/HAND_PROOF.md` §7) | `1/4` |
| both flip, `lam h = 1/2`, `lam o ≠ 1` | write window | adaptive |

The write-window adversary works as follows. One robot is frozen inside a
colour-flipping write window, so its light reads as either colour. The other
robot Looks while it is frozen, always reading its own colour. Before its final
Look, the active robot completes zero, one or two whole cycles towards the
frozen robot. It picks the number so that the frozen robot does not land on it.
Then the frozen robot moves, and the roles exchange. This round does not close
up to an affine map, so the infinite execution is built step by step through
`Run.lean`. That is why the construction needs no eigenvector.

Every adversary has the following properties:

- all motion is rigid, so the result holds for every `δ`;
- no robot ever Looks while co-located, so the co-located behaviour is never used;
- every robot reads its own colour off the other robot, so the mixed-colour
  entries are never used.

The two non-atomic powers are each used in exactly one case. The in-flight read
of a moving robot is used only by the Viglietta-shape case. The ambiguous
regular-light read is used only by the write-window case.

## Class `ℒ`, whatever the frames (`ClassL.lean`)

```lean
def FrameFree (A : Algorithm) : Prop :=
  ∀ (r : Robot) (γ : Colour) (p s t s' t' : ℝ), s ≠ 0 → s' ≠ 0 →
    r.after A (.look γ p s t) = r.after A (.look γ p s' t')

theorem no_mirror_of_frameFree (hA : FrameFree A) : ¬ SolvesRendezvousMirror δ A

def classL (R : Colour → Colour → Colour × ℝ) : Algorithm :=
  fun κ γ x y => ((R κ γ).1, (1 - (R κ γ).2) * x + (R κ γ).2 * y)

theorem no_classL_mirror (R : Colour → Colour → Colour × ℝ) :
    ¬ SolvesRendezvousMirror δ (classL R)
```

`classL R` is Viglietta's class `ℒ`: the rule `R` maps the two lights to the
next colour and to the fraction `λ`, and the robot heads for
`(1 - λ) * own + λ * other`. `ruleTable R T` adds the test "do the two robots
stand together?", as in the rule tables of the first version. Both are
`FrameFree`: a Look has the same effect in every frame. Any execution can then
be rewritten with whatever frames a model prescribes, so the main theorem
applies. `SolvesRendezvousMirror` (mirror-image frames of unit `1`, defined
below) is the weakest requirement of the development; the corollaries
`no_classL_fixedUnit`, `no_classL_unitOne`, `no_classL_fixedFrame` and
`no_classL_oriented` restate the result for the other models.

So class `ℒ` is settled in every model. The two sections that follow are about
algorithms that do read their frame.

## Fixed units

Here each robot keeps one unit for the whole execution: every frame of robot
`i` has `|s| = u i`. Orientation and origin are still chosen at every Look.
There are three nested requirements, each weaker than the previous one:

- `SolvesRendezvous`: frames chosen afresh at every Look;
- `SolvesRendezvousFixedUnit`: each robot keeps its unit, for every choice of
  units;
- `SolvesRendezvousUnitOne`: both robots measure in one common unit, known to
  the algorithm.

Every theorem below refutes `SolvesRendezvousUnitOne`, the weakest
requirement, so it also refutes `SolvesRendezvousFixedUnit`. The adversary
gives both robots unit `1` and takes only *unit Looks*: the looker stands at
`0` and sees the other robot at the true distance `x`. The algorithm then acts
like a table indexed by colours **and distance**. Only its same-colour entries
are consulted: `ncU A κ x` (next colour) and `lamU A κ x` (fraction of the way
to the other robot) for a robot of colour `κ` that reads `κ` at distance `x`.
Every Look reads the looker's own colour; the mixed-colour entries are never
used and are unrestricted.

### The three-move theorem (`Relay.lean`)

```lean
theorem no_rendezvous_threeMoves
    (hL : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1) :
    ¬ SolvesRendezvousUnitOne δ A
```

If a robot that reads its own colour always stays, heads for the midpoint or
heads for the other robot, the algorithm fails, **however the choice and the
next colour depend on the colour and on the measured distance**. These are the
three moves of the rule tables, chosen by a rule that may read the distance:
a larger family than Viglietta's class `ℒ`, where the rule reads the lights
only. It contains every "octave algorithm" of `proof/fixed_unit_search.py`,
for any number of bands. `no_rendezvous_threeMoves_near` only needs the
hypothesis below some distance `X`, and `no_rendezvous_threeMoves_fixedUnit`
is the fixed-unit corollary.

The proof has three adversaries.

| Theorem | File | Hypothesis | Adversary |
|---|---|---|---|
| `no_rendezvous_of_endless_simple_run` | `Chains.lean` | from some colour and distance, synchronous steps (entry not heading for the midpoint) and solo steps (entry keeping the colour) can go on for ever without meeting a halve-and-flip entry | the adaptive adversary of `FixedUnit.lean`, run from that start |
| `no_rendezvous_of_keep_halve_nearby` | `Chains.lean` | some colour is kept, heading for the midpoint, at arbitrarily small distances | both robots head for the midpoint; the first to land sidesteps twice while it sees the other **in flight**; the colour never changes. The two Looks see the same flight at points out of order, which `ReadablePos` allows; nothing else in the development reads a flight twice |
| `no_rendezvous_of_flip_threeMoves_zone` | `Relay.lean` | below some `ε`, every same-colour reading flips, with fraction `0`, `1/2` or `1` | the relay: one robot is always frozen inside a flipping write window |

`threeMoves_necessary` (`Chains.lean`) combines the first two: a three-move
algorithm that solved rendezvous would flip at every small enough distance.
The relay then refutes it. Its invariant `Relay` says: one robot is frozen at
`u`, owing a move to `v`; the other is idle at `w`, away from `u` and `v`; and
the state is not the one from which a stand-off on `v` is forced. One relay
step lets the idle robot Look and enter its own window, lands the frozen robot,
and swaps the roles. When both head for the same point, the robot that lands
there leaves again; if it must leave for the other robot's place, the two swap
places and the one that lands first reads the other in flight (`crossSeg`),
the only in-flight read of the relay.

### Arbitrary moves (`Zones.lean`, `Uniform.lean`)

For algorithms with other moves the question is open in general. These
theorems make no assumption on the moves unless stated. Say that colour `κ`
*flips up to `x`* (`FlipZone A κ x`) if a `κ`-robot reading `κ` flips at every
distance in `(0, x]`.

| Theorem | Hypothesis |
|---|---|
| `no_rendezvous_of_no_halve_flip` (`FixedUnit.lean`) | no entry both flips and heads for the midpoint |
| `no_rendezvous_of_endless_keep_run` | from some distance, a robot alone keeps its colour for ever |
| `no_rendezvous_of_flip_zones` | whenever `κ` flips up to `x`: `κ` does not head for the other robot at `x`, and the other colour does not flip in place at `x` |
| `no_rendezvous_of_convex` | every same-colour move has `0 ≤ λ ≤ 1`, and whenever `κ` flips up to `x`, `κ` does not head for the other robot at `x` |
| `no_rendezvous_of_keeps_nearby` | each colour is kept at arbitrarily small distances |
| `no_rendezvous_of_flip_partway` | a robot that flips never stays put and never goes all the way |
| `no_rendezvous_of_always_flip` | every same-colour reading flips, none heads for the other robot, and the two colours never both stay at one distance (the write-window adversary, distance by distance) |
| `no_rendezvous_of_reach_and_halve` | up to some `X`, one colour flips and heads for the other robot, the other flips and heads for the midpoint (the in-flight livelock) |
| `no_rendezvous_of_distance_independent` | the same-colour entries do not depend on the distance |

`no_rendezvous_of_clear` is the common core of the "flip zone" results. Its
invariant is `BothIdle ∨ OnDest`, where `OnDest` is the state two simultaneous
halve-and-flip Looks lead to: one robot stands on the destination of the
other, frozen one. The robot standing there escapes by reading the other **in
flight** at a distance where it keeps its colour (`escapeSeg`), or by a run of
cycles inside the frozen robot's window (`window_run`, by induction on the
keep-run).

### What is not covered

- A stricter model in which successive Looks see a robot in flight at
  successive points. There the keep-and-halve chain is not available, and
  the three-move theorem is proved only when it follows from the other two
  adversaries or from `no_rendezvous_of_convex`. `proof/own_colour_search.py
  --monotone` still refutes every band table with two or three bands.

- Algorithms with other moves that satisfy none of the hypotheses above. By
  the theorems, such an algorithm has a halve-and-flip entry, its same-colour
  entries depend on the distance, and some colour `κ` flips up to some `x`
  where `κ` heads for the other robot or the other colour flips in place.
- Robots that also keep their **orientation**: the adversaries above choose the
  orientation at every Look. The next section treats that model.

## Fixed frames: unit and orientation

`Oriented.lean` takes the choice of orientation away from the adversary as
well. Robot `i` Looks only in frames `z ↦ o i * z + t`, with one signed scale
`o i` for the whole execution. Only the origin `t` is still chosen per Look.

- `SolvesRendezvousFixedFrame`: every fair execution gathers, for every choice
  of the nonzero scales `o 0`, `o 1`. `SolvesRendezvousFixedUnit` implies it.
- `SolvesRendezvousMirror`: the same for the mirror-image frames `sg 0 = 1`,
  `sg 1 = -1` only. `SolvesRendezvousFixedFrame` implies it, and so does
  `SolvesRendezvousUnitOne`.

Every theorem below except `no_oriented_threeMoves` refutes
`SolvesRendezvousMirror`, the weakest of all the requirements. The
orientations must be opposite: with one common orientation the robots would
see each other on different sides, and "go to the other robot if it is on your
positive side" would gather them.

With mirror-image frames both robots see each other at the same **signed**
coordinate `y`: the position of robot `1` minus the position of robot `0`. It
changes sign when the robots swap places. So the algorithm reads one more
shared bit than with fixed units, the *side*. The same-colour entries
`ncU A κ y` and `lamU A κ y` are now consulted at every `y ≠ 0`, and the
entries at `y` and `-y` are unrelated: in effect the algorithm has two
distance-indexed tables, one per side.

**The three-move theorem is not proved for fixed frames.** It is proved when
the moves do not read the distance, and in general every three-move algorithm
without a *trap* fails ("One robot always in flight" below). Three steps of the
fixed-unit proof rely on the adversary choosing orientations:

- an entry that keeps the colour and reaches the other robot no longer lets the
  robots swap places for ever, because a swap changes the side;
- for the same reason "at each distance some colour heads for the midpoint",
  on which the relay rests, no longer follows from the simple runs;
- the keep-and-halve chain changes the side at every round.

What is proved for rules that may read the side and the distance:

| Theorem | File | Hypothesis | Adversary |
|---|---|---|---|
| `no_mirror_of_endless_simple_run` | `Oriented.lean` | from some colour and signed coordinate, synchronous and solo steps can go on for ever without meeting a halve-and-flip entry | as with fixed units; a synchronous step multiplies the coordinate by `1 - 2λ`, so it changes the side when `λ > 1/2` |
| `no_mirror_of_no_halve_flip` | `Oriented.lean` | no entry both flips and heads for the midpoint | corollary |
| `no_mirror_of_keep_stay`, `no_mirror_of_both_stay` | `OrientedZones.lean` | some entry keeps and stays; at some coordinate both colours stay | corollaries |
| `no_mirror_of_convex` | `OrientedZones.lean` | every same-colour move has `0 ≤ λ ≤ 1`; no entry keeps and reaches; and no colour that flips at every coordinate between `0` and `y` (`FlipRay`) reaches at `y` | `BothIdle ∨ OnDest`, as in `Zones.lean`, with signed coordinates |
| `no_mirror_of_no_reach` | `OrientedZones.lean` | every same-colour move has `0 ≤ λ < 1` | special case of the previous one |
| `no_mirror_of_flip_move_zone` | `OrientedRelay.lean` | up to some `ε` on both sides, every same-colour reading flips and has `λ = 1/2` or `λ = 1` | the relay, with one new step |
| `no_mirror_of_no_trap` | `OrientedFlight.lean` | up to some `ε` on both sides, the three moves, and no trap | one robot always in flight, and a stay relay at the bad pairs (below) |

In each of them the next colour and the fraction may depend in any way on the
colour, the distance and the side. `no_fixedFrame_of_no_halve_flip`,
`no_fixedFrame_of_no_reach` and `no_fixedFrame_of_flip_move_zone` restate
three of them for `SolvesRendezvousFixedFrame`.

The relay of `OrientedRelay.lean` has no entry that stays, so its frozen robot
always owes a real move (`RelayO` is `Relay` plus `u ≠ v`), and it needs no
assumption relating the two colours at one coordinate. Its new step is
`flightO`. When a plain handover would lead to the fatal state, the frozen
robot is about to move away from the idle one, which already has the colour
the frozen robot is taking. The frozen robot then takes off, and the idle
robot reads it **in flight** at the midpoint of its path.

`threeMoves_mirror_necessary` puts the three results together. A three-move
algorithm that solved rendezvous with mirror-image frames would have:

- an entry that flips and heads for the midpoint;
- an entry that reaches the other robot, either keeping the colour or at the
  end of a `FlipRay`;
- at arbitrarily small distances, an entry that keeps the colour or stays put.

`threeMoves_mirror_trap` and `threeMoves_mirror_flip_side`
(`OrientedFlight.lean`, below) say much more: such an algorithm would have
traps at arbitrarily small distances, hence a side on which both colours flip
near zero.

### Macro-steps and closed sets (`OrientedSteps.lean`)

The theorems above each assume something about a whole range of coordinates.
A *macro-step* assumes only what it consults. Write `[κ, y]` for both robots
idle with colour `κ`, seeing each other at the signed coordinate `y`.
`MStep A κ y κ' y'` says that some gather-free segment leads from `[κ, y]` to
`[κ', y']`. It has six constructors:

| Step | Entries consulted | What happens |
|---|---|---|
| `sync` | `(κ, y)` does not head for the midpoint | both Look at once, both move |
| `solo` | `(κ, y)` keeps the colour, does not reach | one robot completes a cycle |
| `escape` | `(κ, y)` flips and halves; `(!κ, θ·y/2)` keeps and moves | both head for the midpoint; the first to land sees the other **in flight**, keeps its colour and steps off |
| `window` | `(κ, y)` flips and halves; `(!κ, y/2)` flips, not reaching; then `κ` flips again | the first to land completes a cycle inside the other's write window, and Looks again |
| `stagger` | `(κ, y)` flips and reaches; `(!κ, -θ·y)` and `(!κ, -y)` flip | both head for each other's place; the first to land reads the other **in flight** on its way out, the other reads the first inside its window: two different coordinates, so two midpoint moves no longer collide |
| `hop` | `(κ, y)` keeps and reaches; `(κ, -θ·y)` and `(κ, -y)` flip | the same after two moves that keep the colour |

`θ ∈ (0, 1]` is the adversary's choice of where a robot is seen in flight. The
fractions are arbitrary reals: nothing here is specific to the three moves.

```lean
theorem no_mirror_of_closed (G : Colour → ℝ → Prop) (h0 : ∃ κ y, y ≠ 0 ∧ G κ y)
    (hstep : ∀ κ y, y ≠ 0 → G κ y → ∃ κ' y', G κ' y' ∧ MStep A κ y κ' y') :
    ¬ SolvesRendezvousMirror δ A
```

If some non-empty set of pairs `(κ, y)` is closed under macro-steps, the
algorithm fails. `mstep_seg` realises each step by an explicit segment
(`staggerO` and `hopO` are twenty events long).

`no_mirror_of_stay_halve_side` is a relay that never passes through `[κ, y]`:
if on one side, up to some distance, one colour flips and stays and the other
flips and moves part of the way, the algorithm fails whatever it does on the
other side. The frozen robot owes no move, so the robots never change side.

### One robot always in flight (`OrientedFlight.lean`)

The adversaries above return to a configuration with both robots idle, or keep
one robot frozen in a write window. This one keeps a robot **in flight**. Its
invariant `Flight` says only: robot `Z` is in flight, robot `X` is idle and not
on the landing point, and they have one colour. It assumes nothing about the
entries. What the adversary does next depends on the entry `X` would use if it
saw `Z` on its landing point:

| Entry at the landing point | What the adversary does | Segment |
|---|---|---|
| keeps and halves | `Z` lands, `X` takes off | `idleKeep` |
| keeps and reaches | `Z` lands; `X` takes off, `Z` sees it on its starting point and takes off once `X` has landed | `idleHop` |
| flips and reaches | `Z` lands; `X` Looks, `Z` Looks inside the write window of `X`, they swap places | `idleSwap` |
| flips and halves | `X` reads `Z` **elsewhere on its path**, at a point chosen so that the two destinations differ; if that entry flips, `Z` lands and Looks inside the window of `X` | `elseKeep`, `elseFlip` |
| flips and stays | `Z` lands, both robots flip in place, and the entry of the other colour at the same coordinate decides, as in the rows above | `idleToggle` |

The flip-and-halve entry is the one that stops the simple runs and the
macro-steps from both robots idle. Here it costs nothing: a robot in flight can
be seen at infinitely many points, and at most four of them are excluded
(`exists_point`).

The last row fails in one case: the other colour flips and halves at that
coordinate. This is a **bad pair** (`BadPair A t y`: colour `t` flips in place
at `y`, the other colour flips and heads for the midpoint).

At a bad pair the adversary freezes one robot inside a flipping write window in
which it owes no move, and lets the other complete its flip (`idleFreeze`).
This is a second invariant, `Stay`. The idle robot then heads for the midpoint,
flipping back to `t`, and reads the frozen robot again from there, at the
coordinate `y / 2` (`stay_step`):

| At `y / 2`, on that side | What the adversary does | Segment |
|---|---|---|
| `t` keeps somewhere in `(0, y/2]` | both robots are released and head for the midpoint; the first to land sees the other in flight at that entry and steps off | `stayEscape` |
| `t` flips and halves | the idle robot takes off, the frozen one completes its stay | `stayHalf` |
| `t` flips in place | the two robots exchange their roles: `Stay` again if `y / 2` carries a bad pair, both released otherwise | `stayNext`, `release` |
| `t` flips and reaches; the other colour keeps somewhere in `(0, y/2]` | the robot that was frozen sees the other in flight and steps off | `reachEscape` |
| `t` flips and reaches; the other colour flips in place | it flips in place, reads the old colour, and the two swap places | `reachToggle` |
| `t` flips and reaches; the other colour flips and halves | one more cycle at `y / 4`, where `t` flips | `reachHalfToggle`, `reachHalfMove` |

What is left is a **trap**:

```lean
def Trap (A : Algorithm) (t : Colour) (y : ℝ) : Prop :=
  BadPair A t y ∧ lamU A t (y / 2) = 1 ∧ lamU A (!t) (y / 2) = 1 ∧
    FlipRay A t (y / 2) ∧ FlipRay A (!t) (y / 2)

theorem no_mirror_of_no_trap {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ κ y, y ≠ 0 → |y| ≤ ε → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1)
    (htrap : ∀ t y, y ≠ 0 → |y| ≤ ε → ¬ Trap A t y) :
    ¬ SolvesRendezvousMirror δ A
```

A bad pair at `y`; at `y / 2` both colours reach the other robot; and both
colours flip at every coordinate between `0` and `y / 2`. The hypotheses are
needed only up to a distance `ε`, on both sides. Consequences:

| Theorem | Statement |
|---|---|
| `threeMoves_mirror_trap` | a three-move solution has traps at arbitrarily small distances |
| `threeMoves_mirror_flip_side` | so on one side both colours flip at every small enough coordinate |
| `no_mirror_of_no_bad_pair` | a three-move algorithm without bad pair fails |
| `no_mirror_of_never_stay` | a three-move algorithm that never stays fails, whatever it does with the colours |
| `no_mirror_of_side_only_moves` | a three-move algorithm fails if its *moves* read the colour and the side only; the next colour may read the distance too. A trap needs a colour that stays at `y` and reaches at `y / 2` |

The last one contains `no_mirror_of_side_only_threeMoves` below, with a proof
that does not go through the 1296 tables. Each of these has a
`no_fixedFrame_…` version.

`proof/flight_check.py` runs this adversary, event by event, on random tables
whose entries are drawn independently at every coordinate. It never gathers
the robots and stops only at traps.

At a trap, `stay_step` has no move left. The adversary can still avoid the
`Stay` configuration there. For instance, a robot that stands on the starting
point of the other robot's flight can read it halfway and leave on the other
side. Whether the adversary can always avoid it is the open question.

### Rules that read the side only (`OrientedSide.lean`)

```lean
theorem no_mirror_of_side_only_threeMoves (hside : SideOnly A)
    (hL : ∀ κ y, y ≠ 0 → lamU A κ y = 0 ∨ lamU A κ y = 1 / 2 ∨ lamU A κ y = 1) :
    ¬ SolvesRendezvousMirror δ A
```

`SideOnly A` says that the same-colour entries depend on the colour and on the
sign of `y` only. Such an algorithm is a table with four entries (colour ×
side), each of one of six kinds (`Kind`): 1296 tables. The proof:

- `aedge T` is a graph on the four nodes (colour, side); `aedge_sound` turns
  each edge into a macro-step, for every coordinate on that side;
- `coveredB T` computes whether one of the fifteen non-empty sets of nodes is
  closed, or the relay on one side applies;
- `cover` states that `coveredB` is true for every table. Lean proves it by
  evaluating the 1296 cases in its kernel (no `native_decide`).

Of the 1296 tables, 1171 have an endless simple run, 121 more have a closed set
that uses the other macro-steps, and 4 need the relay on one side.

### Fixed orientation, free units (`OrientedOnly.lean`)

`SolvesRendezvousOriented`: each robot keeps the orientation of its frame; the
adversary still chooses the unit and the origin at every Look. It sits between
`SolvesRendezvous` and `SolvesRendezvousFixedFrame`. In this model distances
carry no information, so every algorithm acts like a table with four
same-colour entries, those at the coordinates `1` and `-1`.

```lean
theorem no_oriented_threeMoves
    (hL : ∀ κ, (lamU A κ 1 = 0 ∨ lamU A κ 1 = 1 / 2 ∨ lamU A κ 1 = 1) ∧
      (lamU A κ (-1) = 0 ∨ lamU A κ (-1) = 1 / 2 ∨ lamU A κ (-1) = 1)) :
    ¬ SolvesRendezvousOriented δ A
```

The proof reduces to the previous theorem through `scaleFree A`, the algorithm
that rescales its snapshot so that the other robot stands at distance `1`. A
Look of `scaleFree A` in a frame of scale `±1` computes what `A` computes in
the frame with the same orientation and the distance as unit
(`after_rescale`).

### What is open with fixed frames

Whether every three-move algorithm fails when its rule reads **both** the side
and the distance. By `no_mirror_of_no_trap` the only candidates left are the
algorithms with traps at arbitrarily small distances, on a side where both
colours flip near zero.

`proof/own_colour_search.py --sides --classify` counts which theorem covers
each three-move table that reads the colour, the side and one of two distance
bands (the theorems are tried in this order; for the closed sets the script
searches for a cycle of macro-steps, with `θ` in a fixed list):

| | two bands and side |
|---|---:|
| endless simple run | 1 550 991 |
| `no_mirror_of_convex` | 5 649 |
| `no_mirror_of_flip_move_zone` | 80 |
| `no_mirror_of_no_bad_pair` | 64 240 |
| `no_mirror_of_no_trap`, with a bad pair | 56 704 |
| `no_mirror_of_stay_halve_side` | 16 |
| `no_mirror_of_closed`, a closed set found | 1 680 |
| not covered | 256 |
| all tables | 1 679 616 |

The 256 uncovered tables form 32 classes up to exchanging the colours,
exchanging the sides and shifting the bands. Each has a side on which every
entry flips, with a bad pair in one band and both colours reaching in the
other. Before `OrientedFlight.lean` there were 12 120 uncovered tables, and
before `OrientedSteps.lean` 122 896.

`proof/own_colour_search.py --sides` refutes every one of the 1 679 616 tables
by exploration, the uncovered ones included.

With three bands (6^12 = 2 176 782 336 tables) the answer is exhaustive too,
thanks to `no_mirror_of_no_trap`: only the tables with a trap are left. Up to
exchanging the colours, exchanging the sides and shifting the bands there are
110 592 of them, not counting those with an entry that keeps and stays or with
both colours staying in one band on one side. 71 032 have an endless simple
run, and `proof/own_colour_search.py --m 3 --sides --traps` refutes each of
the other 39 560 by exploration (4 h 35 min on a busy 8-core laptop; the final
checkpoint is `results/trap-tables-m3.json`). So every table with one, two or
three bands is refuted, by a Lean theorem unless it has a trap and by the
explorer otherwise. No counter-example is known. That is evidence, not proof.

Two further questions are open. With a fixed orientation and free units,
the three moves are settled, but algorithms whose four entries use other fractions
are not. And every result of this section uses mirror-image orientations and a
common unit; the adversary could also give the robots different units.

All theorems depend on the three standard axioms only.
