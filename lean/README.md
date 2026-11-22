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

With **fixed units** each robot keeps its unit of length, so an algorithm can
react to the distances it measures. `RegularLights.no_rendezvous_classL` (in
`RegularLights/Relay.lean`) proves the same impossibility for every algorithm
whose same-colour moves are `Stay`/`ToHalf`/`ToOther`, however the rule depends
on the measured distance, even when both robots share a known unit. For
arbitrary moves with fixed units there are partial results, and the general
case is open (see "Fixed units" below).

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
| `Chains.lean` | Fixed units: the endless simple run, the keep-and-halve chain, and what a class-`L` solution must look like. |
| `Relay.lean` | Fixed units: the relay in a flip zone, and the class-`L` theorem. |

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

### The class-`L` theorem (`Relay.lean`)

```lean
theorem no_rendezvous_classL
    (hL : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1) :
    ¬ SolvesRendezvousUnitOne δ A
```

If a robot that reads its own colour always stays, heads for the midpoint or
heads for the other robot, the algorithm fails, **however the choice and the
next colour depend on the colour and on the measured distance**. This is
Viglietta's class `L` with distance-dependent rules; it contains every "octave
algorithm" of `proof/fixed_unit_search.py`, for any number of bands.
`no_rendezvous_classL_near` only needs the hypothesis below some distance `X`,
and `no_rendezvous_classL_fixedUnit` is the fixed-unit corollary.

The proof has three adversaries.

| Theorem | File | Hypothesis | Adversary |
|---|---|---|---|
| `no_rendezvous_of_endless_simple_run` | `Chains.lean` | from some colour and distance, synchronous steps (entry not heading for the midpoint) and solo steps (entry keeping the colour) can go on for ever without meeting a halve-and-flip entry | the adaptive adversary of `FixedUnit.lean`, run from that start |
| `no_rendezvous_of_keep_halve_nearby` | `Chains.lean` | some colour is kept, heading for the midpoint, at arbitrarily small distances | both robots head for the midpoint; the first to land sidesteps twice while it sees the other **in flight**; the colour never changes. The two Looks see the same flight at points out of order, which `ReadablePos` allows; nothing else in the development reads a flight twice |
| `no_rendezvous_of_flip_classL_zone` | `Relay.lean` | below some `ε`, every same-colour reading flips, with fraction `0`, `1/2` or `1` | the relay: one robot is always frozen inside a flipping write window |

`classL_necessary` (`Chains.lean`) combines the first two: a class-`L`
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

For algorithms outside class `L` the question is open in general. These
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
  the class-`L` theorem is proved only when it follows from the other two
  adversaries or from `no_rendezvous_of_convex`. `proof/own_colour_search.py
  --monotone` still refutes every band table with two or three bands.

- Algorithms outside class `L` that satisfy none of the hypotheses above. By
  the theorems, such an algorithm has a halve-and-flip entry, its same-colour
  entries depend on the distance, and some colour `κ` flips up to some `x`
  where `κ` heads for the other robot or the other colour flips in place.
- Robots that also keep their **orientation**. The adversaries above choose the
  orientation at every Look. With fixed mirror-image orientations both robots
  see on which side the other stands, and that side changes when they swap
  places, which several adversaries make them do.
  `proof/own_colour_search.py --sides` finds no counter-example.

All theorems depend on the three standard axioms only.
