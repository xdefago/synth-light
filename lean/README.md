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

**Without reading a robot in flight.** `RegularLights.no_two_colour_algorithm_noFlight`
(in `RegularLights/NoFlight.lean`) refutes the weaker `SolvesRendezvousNF`,
which quantifies only over executions whose Looks see the other robot at its
position: the theorem holds without the convention that a Look may catch a
moving robot anywhere on its path. The price is one move that stops short, in
the Viglietta-shape case; with rigid moves alone some algorithm solves
rendezvous without reading in flight (`proof/noflight_check.py`, a search; see
the paper, Section 6). Standard axioms only.

**Viglietta's class `ℒ`** is the special case in which a robot uses its lights
only: its next colour, and the fraction of the way it moves towards the other
robot, are functions of the two colours. Such an algorithm does not read its
frame. So for class `ℒ` the impossibility holds unchanged when each robot
keeps its unit, its orientation, or both: `RegularLights.no_classL_mirror` and
its corollaries, in `RegularLights/ClassL.lean`, which follow from
`no_mirror_of_frameFree` for every algorithm that does not read its frame.

**More than two colours.** `RegularLights/SafeLights.lean` has a model of its
own, with an arbitrary type of colours, for class `ℒ`:

- `Safe.no_classL_safe`: with **safe** lights, no class-`ℒ` algorithm on a
  finite set of colours solves rendezvous, whatever its fractions;
- `Safe.no_classL_regular_of_two_cycle`: with regular lights, a class-`ℒ`
  algorithm fails if a robot that reads its own colour twice in a row can come
  back to the colour it had. So the colours of a solution cycle through at
  least three, and at three colours they form one cycle
  (`Safe.diag_three_cycle_of_regular`).

Everything below about fixed units and fixed frames concerns algorithms
**outside** class `ℒ`, which read the distance or the side. *Three-move* means
that, on reading its own colour, a robot stays, heads for the midpoint or heads
for the other robot (`Stay`/`ToHalf`/`ToOther`); the choice among the three may
depend on more than the lights.

With **fixed units** each robot keeps its unit of length, so an algorithm can
react to the distances it measures. `RegularLights.no_rendezvous_of_convex_near`
(in `RegularLights/Convex.lean`, Theorem 32(1) of the note) proves the same
impossibility, even when both robots share a known unit, for every algorithm that,
at small distances, sends a robot that reads its own colour to a point between
itself and the other robot, both included:

```lean
theorem no_rendezvous_of_convex_near (hX : 0 < X)
    (h : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1) :
    ¬ SolvesRendezvousUnitOne δ A
```

The fraction of the way and the next colour depend on the measured distance in any
way. So a solution with fixed units would have to move, at arbitrarily small
distances, away from the other robot or past it.

`RegularLights.exists_halve_reach_of_unitOne` (in `RegularLights/Rounds.lean`, from
Theorem 32(2) of the note) says what else a solution with a common unit contains: a
distance `d` at which one colour changes and heads for the midpoint, while the other
colour changes at every distance up to `d / 2` (`FlipZone`) and, at `d / 2`, heads
exactly for the other robot:

```lean
theorem exists_halve_reach_of_unitOne (h : SolvesRendezvousUnitOne δ A) :
    ∃ c d, 0 < d ∧ ncU A c d = !c ∧ lamU A c d = 1 / 2 ∧
      FlipZone A (!c) (d / 2) ∧ lamU A (!c) (d / 2) = 1
```

With **no assumption on the moves**, `RegularLights.no_rendezvous_of_always_flips` (in
`RegularLights/AnyMoves.lean`, Theorem 32(3) of the note) proves the impossibility for
every algorithm in which a robot that reads its own colour always changes colour,
countably many distances aside:

```lean
theorem no_rendezvous_of_always_flips (h : ∀ c, {x | 0 < x ∧ ncU A c x = c}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A
```

`RegularLights.no_rendezvous_of_fractions_or_lengths` proves it for every algorithm
whose entries that change the colour move by a fraction of the way taken from a
countable set (the rationals, say) or by a length taken from a finite set, whatever the
entries that keep the colour:

```lean
theorem no_rendezvous_of_fractions_or_lengths {F L : Set ℝ} (hF : F.Countable) (hL : L.Finite)
    (h : ∀ c x, 0 < x → ncU A c x = !c → lamU A c x ∈ F ∨ x * lamU A c x ∈ L) :
    ¬ SolvesRendezvousUnitOne δ A
```

So every table with finitely many distance bands, each with a constant fraction or a
constant length at the entries that change the colour, fails.
`RegularLights.no_rendezvous_of_keep_fractions` proves it for every algorithm in which
each colour, at arbitrarily small distances (uncountably many in every interval
`(0, r)`), keeps itself and moves by a fraction of the way taken from a countable set,
whatever it does elsewhere:

```lean
theorem no_rendezvous_of_keep_fractions {F : Set ℝ} (hF : F.Countable)
    (h : ∀ c x, 0 < x → ncU A c x = c → lamU A c x ≠ 0 → lamU A c x ∈ F)
    (hu : ∀ c r, 0 < r → ¬ {x | 0 < x ∧ x < r ∧ ncU A c x = c ∧ lamU A c x ≠ 0}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A
```

`RegularLights.no_rendezvous_of_countable_lengths_any` proves it for every algorithm in
which each colour takes each length of move other than `0` at countably many distances
only, and moves at uncountably many distances of every interval, whatever its fractions:
unlike `no_rendezvous_of_countable_lengths_lt_two`, a robot may move away from the other
one, or past it, by any amount.

```lean
theorem no_rendezvous_of_countable_lengths_any
    (hlevel : ∀ κ (ℓ : ℝ), ℓ ≠ 0 → {x | 0 < x ∧ x * lamU A κ x = ℓ}.Countable)
    (hmove : ∀ κ p q, 0 ≤ p → p < q → ¬ {x | p < x ∧ x < q ∧ lamU A κ x ≠ 0}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A
```

`RegularLights.no_rendezvous_of_continuous_lengths` proves it for every algorithm in
which the length of move of each colour is a continuous function of the distance,
constant on no interval, whatever the next colours:

```lean
theorem no_rendezvous_of_continuous_lengths
    (hc : ∀ c, ContinuousOn (fun x => x * lamU A c x) (Set.Ioi 0))
    (hn : ∀ c p q, 0 < p → p < q → ∃ x ∈ Set.Ioo p q, ∃ y ∈ Set.Ioo p q,
      x * lamU A c x ≠ y * lamU A c y) :
    ¬ SolvesRendezvousUnitOne δ A
```

All five theorems are cases of
`RegularLights.no_rendezvous_of_no_snare`, which says what a solution would need: a
colour `c` that flips in place on a whole interval of distances; at uncountably many
distances, with uncountably many lengths, its *snare* (in the simplest case, `c` flips in
place at `x`, the other colour flips and halves at `x`, and `c` flips and reaches at
`x / 2`), after which one robot,
alone next to the other one frozen, moves for ever without reaching it (an endless *solo
run*); keeps, of `c`, or of the other colour where `c` flips in place; and, at entries of
the other colour that change the colour, infinitely many lengths of move, each at
uncountably many distances; and, close to `0`, at the entries of the other colour that
keep the colour, countably many lengths of move only, and even at all its entries,
unless they change the colour where uncountably many of the snares close; and, on some interval of
distances, countably many lengths of move only for the other colour: its moves must be
step-like there. Whether an algorithm with all this exists is open. The other theorems for fixed units came first, and most of them say something about such
moves, or about algorithms restricted at few distances only.
`RegularLights.no_rendezvous_threeMoves` (in `RegularLights/Relay.lean`) is about the
algorithms whose same-colour moves are `Stay`/`ToHalf`/`ToOther`.
`RegularLights.no_rendezvous_of_countable_lengths_near` (in
`RegularLights/Fractions.lean`) is about every algorithm whose same-colour
moves, at small distances, are fractions of the way towards the other robot in
`[0, 1]` such that each nonzero **length of move** is used at **countably many
distances** only, and `RegularLights.no_rendezvous_of_countable_lengths_lt_two`
to the same with fractions in `[0, 2)` at every distance: the robot stays or
ends strictly closer to where it saw the other robot, and may overshoot it.
This holds whenever the fractions take countably many values (finitely many,
or the rational ones: `no_rendezvous_of_countable_fractions_near`,
`..._lt_two`), and also for many fractions that vary with the distance, such
as a move to distance `x²`. `RegularLights.no_rendezvous_of_field_lengths` (in
`RegularLights/Lengths.lean`) covers **steps of fixed length**: every algorithm
whose same-colour entries are, at each distance, a fraction of the way that lies
in a countable field `K` (such as `ℚ`) and is not `1`, or a move whose length
lies in `K`, with no condition on the range of the fractions
(`no_rendezvous_of_rational_lengths` for `K = ℚ`; `..._near` versions with
fractions in `[0, 1]` at small distances). `RegularLights.no_rendezvous_of_field_reach`
(in `RegularLights/LengthsReach.lean`) adds `ToOther`: the same holds with the
fraction `1` allowed, unless some colour, on flipping, both stays at one distance
outside `K` and heads for the other robot at another;
`RegularLights.no_rendezvous_of_field_stepoff` allows such a colour too, as long
as the other colour steps off by a fraction of `K` wherever it heads for the
other robot, and `RegularLights.no_rendezvous_of_field_walk` as long as the
robot of the other colour, which may first flip in place or move by lengths of
`K`, ends this **walk** at one of four exits; `RegularLights.no_rendezvous_of_field_escape`
as long as the other colour keeps by a fraction of `K` at some smaller distance
outside `K`; and `RegularLights.no_rendezvous_of_field_walk_null` (in
`RegularLights/LengthsNull.lean`) as long as the walk ends well outside a null
set of distances. `RegularLights.no_rendezvous_of_lattice_three` (in
`RegularLights/LatticeAll.lean`) uses the opposite adversary, which measures only
the distances `d / 2 ^ n`: an algorithm fails if, at those distances, a robot that
reads its own colour stays, heads for the midpoint or heads for the other robot,
with any next colour and whatever it does elsewhere, unless from some `n` on both
colours flip, one halves and the other heads for the other robot, in turn. With
quantized steps of fixed length, `2 ^ ⌊log₂ x⌋` or half of it, this refutes every
table by octaves, with any number of bands, periodic or not
(`no_rendezvous_of_quantized_octaves`). `Lattice.lean`, `LatticeHalve.lean`,
`LatticeCycles.lean`, `LatticeCycles4.lean` and `LatticeRelay.lean` prove special
cases that came first, the first four with rounds of bounded length.
The general case is open: besides snares, keeps, and moves outside `[0, 1]` at
arbitrarily small distances, a solution would need a length of move used at uncountably many
distances or a fraction outside `[0, 2)`; and if its moves come from a countable
field, a colour that, on flipping, stays at uncountably many distances and
heads exactly for the other robot at uncountably many others, where the other
colour does not always step off by a fraction (see "Fixed units" below).

With a **fixed orientation** a robot can also read on which side it sees the
other robot. That extra bit alone does not help:

- `no_mirror_of_side_only` (`RegularLights/OrientedSideAny.lean`): if the rule
  reads the colours and the side, but not the distance, the algorithm fails,
  even when each robot keeps its unit and its orientation. Nothing is assumed
  about the moves: the fraction of the way to the other robot is any real
  number. (`no_mirror_of_side_only_threeMoves`, in `OrientedSide.lean`, is the
  earlier special case of the moves `Stay`/`ToHalf`/`ToOther`.)
- `no_oriented` (`RegularLights/OrientedOnly.lean`): **no algorithm** solves
  rendezvous when each robot keeps its orientation and the adversary chooses
  the unit at every Look. This contains the main theorem.

When the rule reads the side **and** the distance (fixed frames, the strongest
model), **no three-move algorithm solves rendezvous**:
`no_fixedFrame_threeMoves` (`RegularLights/FlightGameMain.lean`). The proof
has two parts. First, a three-move solution is pinned down to one shape.
`no_mirror_of_no_trap` (`RegularLights/OrientedFlight.lean`): a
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
(`threeMoves_mirror_flip_side`). Whatever its moves, an algorithm also fails if
on one side some colour keeps and heads for the midpoint on intervals
arbitrarily close to zero (`no_mirror_of_keep_halve_intervals`, in
`RegularLights/OrientedSteps.lean`). This refutes every table indexed by the
octave of the distance that has an entry that keeps and halves
(`no_mirror_of_keep_halve_scaling`).

Second, traps do not help. `flight_game`: from a flight that does not lead
into a trap (one that is not *doomed*), the adversary reaches another one, or
both robots idle at an entry from which such a flight starts. The case
analysis has two real parameters; a script writes it as 106 proof trees, and
the kernel checks them with a checker that is proved sound
(`FG.cover_sound`). See "Fixed frames" and "Around the traps" below.

Beyond the three moves, `no_fixedFrame_free_of_no_trap`
(`RegularLights/FlightFreeMain.lean`): an algorithm whose same-colour
fractions lie in `[0, 1]` at small distances, and that uses each nonzero
displacement at countably many coordinates (for instance with rational
fractions), fails with fixed frames unless it has traps at arbitrarily small
distances. It rests on `flight_free`, the game above with the displacement of
each entry as a real parameter: twelve generated proof trees, checked by the
kernel with a second checker that is proved sound (`FF.tree_sound`).

Such an algorithm fails with traps too: `no_fixedFrame_free`
(`RegularLights/FlightFreeAll.lean`, Theorem 63 of the note). **This theorem,
and no other of the development, uses `native_decide`.** One case of its proof
(a flight that lands on an entry that flips with a fraction strictly between 0
and 1, on a side whose entries all flip) has proof trees with 444 000 nodes,
too large for the kernel. They are written as bytes and the same checker is
run on them as compiled code. So `no_fixedFrame_free` depends on the axioms
`Lean.ofReduceBool` and `Lean.trustCompiler` besides the three standard ones.
See "Every fraction at once" below.

Steps of fixed length, and fractions outside `[0, 1]`, are covered when they
come from a countable field: `no_fixedFrame_of_field_lengths`
(`RegularLights/OrientedLengths.lean`, Theorem 65 of the note) is
`no_rendezvous_of_field_lengths` for fixed frames. If, at each signed
coordinate `y`, the same-colour fraction lies in a countable field `K` (such as
`ℚ`) and is not `1`, or the displacement `y * λ(y)` lies in `K`, the algorithm
fails, whatever the range of the fractions
(`no_fixedFrame_of_field_lengths_near`: fractions in `[0, 1]` at small
distances). The adversary of `Lengths.lean` carries over unchanged, with the
three standard axioms only. See "Fractions or lengths from a countable field,
fixed frames" below.

`ToOther` can be added as with fixed units (`no_fixedFrame_of_field_reach`,
`no_fixedFrame_of_field_stepoff`, `RegularLights/OrientedLengthsReach.lean`,
Theorem 66 of the note). Entries that keep the colour and head exactly for the
other robot, which a free orientation refutes separately (a synchronous swap
that repeats), are allowed: the adversary makes the robots cross or land on one
another at them. One more hypothesis is needed only where the robot that steps
off flips: then the colour that flips both ways has no such entry at
coordinates outside `K`. See "Fixed lengths and `ToOther`, fixed frames"
below.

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
`Uniform.lean`, `Chains.lean`, `Relay.lean`, `Fractions.lean`, `Lengths.lean`,
`LengthsReach.lean`, `LengthsNull.lean`, `Lattice.lean`, `LatticeHalve.lean`, `LatticeCycles.lean`, `LatticeCycles4.lean`, `LatticeRelay.lean`, `LatticeAll.lean`, `Convex.lean`, `AnyMovesBase.lean`, `SoloRuns.lean` and `AnyMoves.lean` do, for every algorithm that always changes colour on reading its own, for every algorithm whose entries that change the colour move by countably many fractions or finitely many lengths, for every algorithm whose colours keep themselves and move, close to zero, by countably many fractions, for every algorithm whose lengths of move are each taken at countably many distances and whose colours move on every interval, whatever the fractions, for every algorithm whose lengths of move are continuous functions of the distance, constant on no interval, for every algorithm whose same-colour moves are fractions
in `[0, 1]` near zero (among them `Stay`/`ToHalf`/`ToOther`), or in `[0, 2)` everywhere, each length of move being used at
countably many distances, for every
algorithm whose moves are fractions or lengths from a countable field (steps of
fixed length among them) unless a colour flips both in place and with
`ToOther` where the other colour does not step off by a fraction, and for other
classes (below).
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
| `NoFlight.lean` | The main theorem without reading a robot in flight: the run lemma keeping track of the Looks, the three adversaries above that read no robot in flight, and for the Viglietta shape write-window turns after one partial move (`no_two_colour_algorithm_noFlight`). |
| `FixedUnit.lean` | Fixed units: the model, unit Looks, and the adaptive adversary for algorithms without a halve-and-flip entry. |
| `Zones.lean` | Fixed units, arbitrary moves: keep-runs, one robot frozen in a flipping write window, and the "flip zone" theorems. |
| `Uniform.lean` | Fixed units: the in-flight livelock with unit Looks, and distance-independent same-colour entries. |
| `Chains.lean` | Fixed units: the endless simple run, the keep-and-halve chain, and what a three-move solution must look like. |
| `Relay.lean` | Fixed units: the relay in a flip zone, and the three-move theorem. |
| `Fractions.lean` | Fixed units: fractions in `[0, 1]` near zero or in `[0, 2)` everywhere, each length of move used at countably many distances (countably many fractions, for instance), by a relay that reads the other robot in flight at chosen points. |
| `Lengths.lean` | Fixed units: fractions other than `1`, or lengths, from a countable field (steps of fixed length, for instance), any range, by the same relay started at a distance outside the field. |
| `Lattice.lean` | Fixed units: an adversary that measures only the distances `d / 2 ^ n`, for algorithms that there flip and halve in one colour and flip and stay or reach in the other; four rounds `roundA`–`roundD`. |
| `LatticeHalve.lean` | The same when the second colour may also halve, never at two consecutive distances `d / 2 ^ n`; fifteen rounds and their decision tree, **generated** by `proof/lattice_gen.py` (do not edit by hand). |
| `LatticeCycles.lean` | Four patterns of period 3 at the distances `d / 2 ^ n`, both colours mixing `Stay`, `ToHalf` and `ToOther`; one round each, **generated** by `proof/lattice_cycles.py` (do not edit by hand). |
| `LatticeCycles4.lean` | The same for 36 patterns of period 4 (6 169 lines, about a minute to build); **generated** by `proof/lattice_cycles.py --period 4` (do not edit by hand). |
| `LatticeRelay.lean` | Rounds of any length on the lattice: the walk towards a robot frozen in its write window (`Walk`, built by induction: `walk_pre`, `walk_full`), the double relay (`roundDR_ok`), any set of pairs `(c, n)` closed under double relays (`no_rendezvous_of_lattice_relay`), and the patterns `P k` of every period `2 k + 1` (`no_rendezvous_of_lattice_Pk`). |
| `LatticeAll.lean` | Every sequence of `Stay`/`ToHalf`/`ToOther` at the distances `d / 2 ^ n` but the eventual alternation of `ToHalf` and `ToOther`: seven passages (`go_freeze` ... `go_cross`), six loops made of them (`loop_one` ... `loop_halve`), and the case analysis on endless walks; quantized tables with any number of bands. |
| `Convex.lean` | Fixed units: same-colour fractions in `[0, 1]` at small distances, depending on the distance in any way, with any next colours. One form (`Fr`), five passages (`fr_freeze` ... `fr_escape`), the states to avoid (`Fatal`), and the step from a good state to a good state (`prog_good`). |
| `AnyMovesBase.lean` | Fixed units, tools for the next files: a countable field closed under a countable-valued map, here the moves (`exists_closed`), the choice of a read point near a distance outside it (`exists_near`, `pick`), states and steps (`Cf`, `st_look` ... `st_cyc`), the snare (`Snare`), solo runs (`soloRun`) and bad snares (`Astray`, `FlightBlind`, `RevBlind`, `BadSnare`). |
| `SoloRuns.lean` | Fixed units: a robot runs alone next to a frozen one that shows both colours (`soloRun_go`); an endless run in which a colour flips infinitely often with one length makes the algorithm fail (`no_rendezvous_of_repeat`); an astray run repeats a length when that colour, while it flips, moves by finitely many lengths of `K` (`Astray.repeats`), and so does an endless run that comes back to its start (`repeat_of_return`); the swap game (`Swap`, `SwapStep`, `no_rendezvous_of_swap`) and its ping-pong case (`no_rendezvous_of_ping_pong`). |
| `Rounds.lean` | A unit for each robot, any two units: the round lemma. With a common unit it proves Theorem 32(2) of the note and the second half of its Corollary 33; the statements for different units are not in the note. From both robots idle with one colour, the adversary lets a robot complete a move and comes back to such a state (`round_or_locked`; `keep_go`, `flip_go`, `closing_go` from the closing run `Wary.closing`, and `flight_go`, a read in flight), except at a locked meeting (`Locked`): both flip and head for one point where neither stands, and each of them, at that point, heads exactly for the place that the other one left and flips at every shorter distance that it can read; with one unit, a colour flips and halves at `d` and the other one flips up to `d / 2` and reaches at `d / 2` (`locked_one_iff`). It uses three properties that every solution with a common unit has (`Wary`, `wary_of_solves`). For a prescribed robot: `round_step`. Consequences: an algorithm that solves rendezvous with given units reaches a locked meeting from every start with one colour (`exists_locked_of_solves`, `no_rendezvous_units_of_noLock`); with fixed units it has a locked meeting for every pair of units (`exists_locked_of_fixedUnit`); with a common unit it has a locked halving (`exists_halve_reach_of_unitOne`, `no_rendezvous_of_no_halve_reach`, which strengthens `no_rendezvous_of_no_halve_flip`), so it fails if no colour reaches at the top of a zone where it always flips (`no_rendezvous_of_flip_zone_reach`, Theorem 32(2): `no_rendezvous_of_flip_zones` without its condition on the other colour), and in particular if no entry that flips reaches (`no_rendezvous_of_flip_no_reach`). Passages and steps with a unit for each robot: `GoU`, `su_look`, `su_move`, `su_cyc`, `soloRunU_go`. |
| `AnyMoves.lean` | Fixed units, moves and next colours that depend on the distance in any way, without restriction: three forms (`Lv`), the step from a form to a form (`lv_step`), the run where a snare closes (`run_exit`, `run_exit'`), with the reads of a flight at any point of its way (`read_seg`, `s2_keep_at`, `s2_flip_at`), the read of the run by the robot that lands at its start (`s2_rev`, `not_revBlind_of_keep`) and the distances from a later phase to that way (`exists_dist_interval`), the dead case (`Dead`) and its ways out when a colour always flips (`walk_K`, `snare_start`); `no_rendezvous_of_no_snare`, `no_rendezvous_of_fractions_or_lengths`, `no_rendezvous_of_keep_fractions`, `no_rendezvous_of_countable_lengths_any`, `no_rendezvous_of_continuous_lengths`, `no_rendezvous_of_always_flips`, and `no_rendezvous_of_rational`, the core of the proof with `K = ℚ`. |
| `LengthsReach.lean` | Fixed units: the same with `ToOther`, unless a colour flips both in place and with `ToOther` where the robot of the other colour does not end its walk (flips in place and moves by lengths of `K`, then a fraction of `K`, or an escape: a keep by a fraction of `K` read in flight) at a good exit; a restart (land, keep-run, cross) replaces the read in flight when the landing robot would head for the reader, and the walk ends with `od_leave` modulo `K`. |
| `LengthsNull.lean` | Fixed units: the walk of `LengthsReach.lean` need only end well outside a null set of distances; the adversary on a countable `K`-subspace of positions that meets the null set only inside `K`, spanned by points chosen outside null sets. |
| `Oriented.lean` | Fixed frames (unit and orientation): the model, mirror-image Looks, and the endless simple run. |
| `OrientedZones.lean` | Fixed frames: algorithms whose same-colour moves never reach the other robot. |
| `OrientedRelay.lean` | Fixed frames: the relay where every reading flips and moves, and what a three-move solution would have to look like. |
| `OrientedRuns.lean` | Fixed frames: flight runs. One robot is in flight and the other Looks at it any number of times; the segments, and `frun_seg`. |
| `OrientedSteps.lean` | Fixed frames: macro-steps between idle configurations, the closed-set criterion, the keep-and-halve chain on one side, and a relay that stays on one side. |
| `OrientedFlight.lean` | Fixed frames: the adversary that keeps one robot in flight, the stay relay at a bad pair, and the theorem that a three-move solution needs a trap. |
| `OrientedSide.lean` | Fixed frames: the three moves when the rule reads the side but not the distance. A case analysis over 1296 tables, done by evaluation. |
| `OrientedSideAny.lean` | Fixed frames: any moves when the rule reads the side but not the distance. Eight kinds of entries, a case analysis over 4096 tables, three flight runs. |
| `OrientedOnly.lean` | Fixed orientation with free units: the model, and the theorem that no algorithm solves rendezvous there. |
| `OrientedLengths.lean` | Fixed frames: fractions other than `1`, or displacements, from a countable field (steps of fixed length, for instance), any range; the adversary of `Lengths.lean` with signed coordinates. |
| `OrientedLengthsReach.lean` | Fixed frames: the same with `ToOther`, under the step-off condition of `LengthsReach.lean`, plus, where the robot that steps off flips, that it does not head for the frozen robot and, if it moves, that no entry of the colour that flips both ways keeps and heads for the other robot at a coordinate outside `K`; the adversary of `LengthsReach.lean` with signed coordinates, and new steps at entries that keep and reach. |
| `FlightGame.lean` | Fixed frames, around the traps: three states of a robot and the four segments between them, doomed flights, and the outcome of one step of the flight game. |
| `FlightGameCheck.lean` | Proof trees for the flight game and a checker for them, as computable definitions: affine forms in two parameters, certificates of comparisons, facts about the table, paths, trees, covers. |
| `FlightGameSound.lean` | The checker is sound (`FG.cover_sound`): a cover that it accepts proves the outcome of the game at every point of its region. |
| `FlightGameCert.lean` | Generated by `proof/flight_cert.py`: 106 proof trees in 20 covers, and for each cover the statement that the checker accepts it, proved by `decide +kernel`. |
| `FlightGameMain.lean` | `flight_game`: from a flight that is not doomed, another one. `no_mirror_threeMoves`, `no_fixedFrame_threeMoves`: no three-move algorithm solves rendezvous with fixed frames. |
| `FlightFreeCheck.lean` | The flight game with every fraction in `[0, 1]`: proof trees whose parameters are the displacements of the entries, and a checker for them (`FF.checkTree`), as computable definitions. |
| `FlightFreeSound.lean` | What the regions, the facts and the paths of such a tree mean in the model; the hypotheses of the game (`FF.Ctx.Sat`); a generic point of a path exists (`FF.Ctx.exists_generic`). |
| `FlightFreeTree.lean` | The checker is sound (`FF.tree_sound`). |
| `FlightFreeCert.lean` | Generated by `proof/flight_free_lean.py`: twelve proof trees (9 132 nodes), and for each the statement that the checker accepts it, proved by `decide +kernel`. |
| `FlightFreeMain.lean` | `flight_free`: from a flight that is not doomed, another one, for fractions in `[0, 1]` with countably repeated displacements, except when the flight lands on an entry that flips with a fraction strictly between 0 and 1 on a side whose entries all flip. `no_mirror_free_of_no_trap`, `no_fixedFrame_free_of_no_trap`: such an algorithm fails unless it has a trap at arbitrarily small distances. |
| `FlightFreeDecode.lean` | Proof trees written as bytes: a machine with a stack and a table, and the function `FF.decode` that runs a program and returns a tree. No theorem. |
| `FlightFreeShortAF.lean`, `FlightFreeShortNT.lean` | Generated by `proof/flight_free_lean.py --short`: the four trees of the case that `flight_free` leaves out, as bytes (8.7 MB), and the statements that the checker accepts the decoded trees, proved by **`native_decide`**. |
| `FlightFreeAll.lean` | `flight_free_short`: the case left out. `flight_free_all`: Proposition 62 of the note. `no_mirror_free`, `no_fixedFrame_free`: Theorem 63, no algorithm with fractions in `[0, 1]` and countably repeated displacements solves rendezvous with fixed frames. These depend on `Lean.ofReduceBool` and `Lean.trustCompiler`. |
| `ClassL.lean` | Algorithms that do not read their frame, Viglietta's class `ℒ` among them: the main theorem holds for them whatever frames the robots keep. |
| `SafeLights.lean` | Any number of colours, class `ℒ`: a model with an arbitrary colour type and a light that is regular or safe; no algorithm with safe lights; the colour cycle of a regular-light solution has at least three colours. |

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

`NoFlight.lean` removes the in-flight read. In the Viglietta-shape case it uses
the execution of `proof/HAND_PROOF.md` §8 instead: write-window turns in which
the active robot completes no whole cycle, after a first move that stops short.
With `w` the idle robot, `u` the frozen one and `v` its destination, a round
of four turns maps `(u - w, v - w) = (a, b)` to `-(1/2)(a + b, b)`, so `a/b`
grows by one per round; the invariant `BlindCond` asks `b ≠ 0` and
`a + k b ≠ b` for every natural `k`. The first move stops at `m = max δ 1`
on its way from `0` to `2m`, which gives `a/b = 3`.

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

## Any number of colours: class `ℒ` with safe lights (`SafeLights.lean`)

A **safe** light is weaker than a regular one: a Look taken inside a write
window may return any colour. The rest of the development has two colours and
regular lights, so this file has its own model:

- colours in an arbitrary type `C`;
- `Alg C`: a class-`ℒ` algorithm, two functions `col : C → C → C` and
  `lam : C → C → ℝ`. A robot with colour `c` that reads `d` adopts `col c d`
  and moves the fraction `lam c d` of the way. The rule is the same when the
  robots are co-located;
- events, write windows, non-rigid moves, `Gathered`, `Initial`, `Execution`
  and `Fair` as in `Model.lean`;
- a parameter `L : Light`. Inside a write window that changes the colour, a
  Look reads the old or the new colour (`regular`) or any colour (`safe`);
- a parameter `fl : Prop`: whether a Look may see a robot inside its flight.

`Solves L fl δ A` asks every fair execution to reach a gathered configuration.
`SolvesEventually L fl δ A` asks for less: from some time on the robots share
one position.

```lean
theorem no_classL_safe [Finite C] [Nonempty C] (fl : Prop) (δ : ℝ) (A : Alg C) :
    ¬ Solves .safe fl δ A

theorem no_classL_regular_of_two_cycle (fl : Prop) (δ : ℝ) (A : Alg C) (c : C)
    (h : diag A (diag A c) = c) : ¬ Solves .regular fl δ A
```

`diag A c = A.col c c` is the colour a robot adopts on reading its own colour.
Both theorems have a `…_eventually` version for `SolvesEventually`. Two
corollaries:

| Theorem | Statement |
|---|---|
| `no_classL_regular_two_colours` | no two-colour class-`ℒ` algorithm solves rendezvous with regular lights. With `fl = False` this is the main theorem for class `ℒ` without the convention that a Look may see a robot in flight |
| `diag_three_cycle_of_regular` | in a three-colour class-`ℒ` algorithm that solves rendezvous with regular lights, `diag A` is a cyclic permutation of the colours |

**The adversary** (`exists_execution_of_periodic`). Every Look reads the
looking robot's own colour, so the colours follow a cycle of `diag A`, which
exists because `C` is finite (`exists_periodic`). The invariant is `Idle`: both
robots idle with one colour of that cycle, at distinct points. From it, one of
four blocks, according to the entry `(c, c)`:

| Entry on `(c, c)` | Block | What happens |
|---|---|---|
| fraction `≠ 1/2` | `blockS` | both Look, both complete; the gap is multiplied by `1 - 2λ` |
| `1/2`, keeps the colour | `blockQ` | one cycle each, one after the other |
| `1/2`, changes the colour, product around the cycle `≠ 1` | `blockT` | robot 1 Looks and stays frozen inside its write window; robot 0 goes once around the colour cycle and takes one more cycle, reading its own colour through the window (`run_ok`); robot 1 moves |
| `1/2`, changes the colour, product `= 1` | `blockU` | robot 1 freezes; robot 0 takes all the cycles but one, Looks and freezes in its turn; robot 1 moves and completes the colour cycle through the window of robot 0; robot 0 moves |

The product is `prodFrom A c k`, over the factors `1 - λ` around the cycle. It
can be `1` only with fractions outside `[0, 1]`.

The light enters through `Window L A c₀` only: inside a write window that takes
a colour of the cycle to the next one, any colour of the cycle can be read.
Safe lights have it (`window_safe`). Regular lights have it when the cycle has
at most two colours (`window_regular`). With three colours or more the proof
needs safe lights, in line with the three-colour algorithms that tolerate
regular lights.

What the proof does not cover: algorithms whose colour rule changes when the
robots are co-located. In `blockT` with a fraction `1` on the cycle, robot 0
reaches the frozen robot and Looks at it from the same point; its colour must
go on changing by the ordinary rule.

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

### Countably repeated lengths (`Fractions.lean`)

```lean
theorem no_rendezvous_of_countable_lengths_near (hX : 0 < X)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hlevel : ∀ κ (ℓ : ℝ), ℓ ≠ 0 →
      {x | 0 < x ∧ x ≤ X ∧ x * lamU A κ x = ℓ}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A

theorem no_rendezvous_of_countable_lengths_lt_two
    (hrange : ∀ κ x, 0 < x → 0 ≤ lamU A κ x ∧ lamU A κ x < 2)
    (hlevel : ∀ κ (ℓ : ℝ), ℓ ≠ 0 → {x | 0 < x ∧ x * lamU A κ x = ℓ}.Countable) :
    ¬ SolvesRendezvousUnitOne δ A
```

`x * lamU A κ x` is the length of the move (`mul_lamU`: the destination the
rule outputs in the robot's frame). If, at every distance up to `X`, a robot
that reads its own colour heads for a point between itself and the other robot,
and each nonzero length of move is used at countably many distances only, the
algorithm fails, however the fraction and the next colour depend on the colour
and the distance. The same holds if, at every distance, the fraction lies in
`[0, 2)`, so that the robot stays or ends strictly closer to where it saw the
other robot, possibly past it. Countably many fractions are a special case
(`level_countable`): `no_rendezvous_of_countable_fractions_near` and
`no_rendezvous_of_countable_fractions_lt_two`. So are many fractions that vary
with the distance; the file checks a move to distance `x²` (the fraction
`1 - x`) as an example. The three-move theorem is the case of the fractions
`0`, `1/2`, `1`, and the file derives it again as a check. Other corollaries:
`no_rendezvous_of_fractions_in_near` (fractions in a
countable set `S ⊆ [0, 1]`), `no_rendezvous_of_fractions_in` (`S ⊆ [0, 2)`),
`no_rendezvous_of_finite_fractions` and `no_rendezvous_of_rational_fractions`
(in `[0, 2)`), and the fixed-unit versions
`no_rendezvous_fixedUnit_of_countable_lengths_near`,
`no_rendezvous_fixedUnit_of_countable_fractions_near` and
`no_rendezvous_fixedUnit_of_countable_fractions_lt_two`.

The adversary keeps one of two invariants. `Held`: one robot is frozen inside a
write window that flips its colour, owing a move, and the other is idle, away
from it and from its destination. `Flying`: one robot is in flight, and the
other is idle, with the same colour, away from the landing point. The steps
are the relay handover and **reads in flight**: when the idle robot has the
colour the frozen robot is writing, the frozen robot takes off and the idle
robot sees it at a point of its path chosen by the adversary. A point `p` that
sends a robot at `w` to a given point `c` has `g(|p - w|) = ±(c - w)`, where `g`
is the length of move; since each length is used at countably many distances,
all but countably many points of a segment send the idle robot elsewhere than
to any given point (`bad_countable`, `exists_generic`, using
`Cardinal.Real.Ioo_countable_iff`); that is how the
adversary avoids every coincidence, without a case analysis on the fractions.
A robot that keeps its colour while the other is frozen completes cycles alone
until an entry flips (`KeepRun`). The adversary is written once, for a set
of positions closed under the moves (`Fractions`): with fractions in `[0, 1]`,
the segment `[0, X]` where the robots start (`Box`); with fractions in
`[0, 2)`, the whole line. The range of the fractions is used at one step only
(`od_leave`): a robot that steps off the frozen robot's destination must not
come back to it alone, and each of its cycles multiplies its offset from the
frozen robot by `1 - λ`, of absolute value at most `1` (`keepRun_factor`).
With a fraction below `0` or from `2` on it can come back. The proof reads
every flight at most once. `proof/fractions_check.py` runs the same adversary,
event by event, on random tables, with fractions in `[0, 1]` and in `[0, 2)`.

### Fractions or lengths from a countable field (`Lengths.lean`)

```lean
theorem no_rendezvous_of_field_lengths_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ x, 0 < x → x ≤ X → 0 ≤ lamU A κ x ∧ lamU A κ x ≤ 1)
    (hent : ∀ κ x, 0 < x → x ≤ X →
      (lamU A κ x ∈ K ∧ lamU A κ x ≠ 1) ∨ x * lamU A κ x ∈ K) :
    ¬ SolvesRendezvousUnitOne δ A

theorem no_rendezvous_of_field_lengths (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → (lamU A κ x ∈ K ∧ lamU A κ x ≠ 1) ∨ x * lamU A κ x ∈ K) :
    ¬ SolvesRendezvousUnitOne δ A
```

Here `K : Subfield ℝ` is countable, for instance `ℚ` (`ratField`). At each
distance, a robot that reads its own colour moves by a fraction of the way that
lies in `K` and is not `1`, or by a length that lies in `K`. A step of fixed
length on a whole range of distances is such a move, and it defeats the choice
of a point of `Fractions.lean`: wherever the other robot is seen on one side,
the destination is the same. The adversary chooses instead the start distance
outside `K`. An offset `g ∉ K` stays outside `K` after a move towards the
target, since the remaining offset is `g * (1 - λ)` with `λ ∈ K`, `λ ≠ 1`, or
`g - ℓ` with `ℓ ∈ K` (`Lengths.res`). So no move ever reaches the other robot,
and the forms of `Fractions.lean` hold with every difference outside `K`
(`HeldK`, `FlyingK`). Reads in flight avoid `c + K` rather than `c`: a point
sending the robot to `c + m` has a length of move outside `K`, which only
fractions of `K` produce, at countably many distances (`Lengths.bad_countable`,
`Lengths.exists_generic`). A handover at a stay compares two destinations that
differ by `g * (1 - 2λ)`, outside `K` unless `λ = 1/2` (`Lengths.sym`). Since no
move reaches, the crossing and the robot stepping off a destination never occur,
and the range of the fractions is used only to keep the robots in `[0, X]` in
the near version. The start avoids an entry that flips and halves if it can;
otherwise every entry at a distance outside `K` flips and halves, and the
invariant is reached after both robots Look at once (`start_halveK`).

Corollaries: `no_rendezvous_of_rational_lengths_near` and
`no_rendezvous_of_rational_lengths` (rational fractions other than `1`, or
rational lengths), `no_rendezvous_of_quantized` (`Stay`, `ToHalf`, steps of
length `2^⌊log₂ x⌋` or half of it, at every distance), and the fixed-unit
versions `no_rendezvous_fixedUnit_of_field_lengths_near` and
`no_rendezvous_fixedUnit_of_field_lengths`. What this leaves out is `ToOther` at
distances outside `K`: a robot that heads exactly for the other one lands where
it was; if that robot leaves by a length of `K`, the offset falls into `K` and
steps of fixed length can close it. `proof/lengths_check.py` runs the adversary,
event by event, on random tables with quantized lengths and fractions inside and
outside `[0, 1]`, and checks the invariant exactly.

### Fixed lengths and `ToOther` (`LengthsReach.lean`)

```lean
theorem no_rendezvous_of_field_reach (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hnostay : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y ≠ 0) :
    ¬ SolvesRendezvousUnitOne δ A
```

At distances outside `K` each same-colour entry is a fraction of `K`, `1`
(`ToOther`) included, or a length of `K`; nothing is assumed at distances in
`K`, nor on the range. The one restriction (`hnostay`): no colour, on flipping,
heads for the other robot at one distance outside `K` and stays where it is at
another. It contains `no_rendezvous_of_field_lengths`. Corollaries:
`no_rendezvous_of_field_reach_near` (fractions in `[0, 1]` up to `X`),
`no_rendezvous_of_rational_reach` (genericity stated with `Irrational`),
`no_rendezvous_of_quantized_reach` (`Stay`, `ToHalf`, `ToOther`, steps of
length `2^⌊log₂ x⌋` or half of it) and `no_rendezvous_fixedUnit_of_field_reach`.

`ToOther` makes a robot land exactly where it saw the other one; if that robot
meanwhile leaves the point by a length of `K`, or stays and later steps off by
one, the gap falls into `K`. The adversary of `Lengths.lean` is changed in two
places. A flight is read only when the landing robot's keep-run towards the
reader does not end by heading for it; otherwise the **restart**
(`flying_stepR`): the robot lands, runs that keep-run while the reader waits
idle (`keepRunSelf_seg`), heads for the reader, and the two cross up to a new
flight (`crossPre`, `crossing_stepR`). The frozen robot's take-off is a flight
too (`held_plus_stepR`). When the frozen robot owes no move, the held form
`HeldR` records that its colour flips in place somewhere outside `K`; by
`hnostay` the idle robot of that colour then never ends its keep-run by heading
for it (`held_sminus_stepR`).

```lean
theorem no_rendezvous_of_field_stepoff (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hstep : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      lamU A (!κ) x ∈ K ∧ (ncU A (!κ) x = κ →
        0 < lamU A (!κ) x ∧ lamU A (!κ) x < 2 ∧
        ∀ z, 0 < z → z ∉ K → lamU A κ z ∈ K → 0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2)) :
    ¬ SolvesRendezvousUnitOne δ A
```

This drops `hnostay` (Theorem 30 of the note; `no_rendezvous_of_field_reach` is
now its corollary). A colour `κ` may flip both in place and with `ToOther`; then,
at each distance `x` outside `K` where `κ` flips with `ToOther`, the other colour
must **step off** by a fraction `s` of `K`, with `0 < s < 2` and `κ`'s
fractions of `K` in `[0, 2]` if it flips (`StepOff`, field `stepoff` of
`LengthsR`). That `s` is neither `0` nor `1` needs no hypothesis: `κ` heads for
the other robot at `x`, so otherwise each colour would stay or reach there, which
`no_rendezvous_of_stay_or_reach_at` refutes (`stepoff_ne_of_solves`). When the idle robot of colour `κ` ends its keep-run by heading for a
frozen robot that stays, the handover leaves the latter on the new frozen
robot's destination; it steps off first (`od_leaveR`). If it keeps its colour,
the frozen robot takes off next. If it flips to `κ`, its keep-run towards the
frozen robot multiplies the offset by factors of `K` of absolute value at most
`1`, up to elements of `K` (`LengthsR.move_factor`, `LengthsR.keepRun_factor`),
the step-off by `1 - s` with `|1 - s| < 1`, so it never comes back to the point
modulo `K`: `od_leave` of `Fractions.lean`, modulo `K`. In Lean this step-off is
the walk of one step (`walkR_of_stepOff`, below). Corollaries:
`no_rendezvous_of_field_stepoff_near` (fractions in `[0, 1]` up to `X`; the
step-off then only needs `s ∈ K`), `no_rendezvous_of_rational_stepoff`,
`no_rendezvous_of_quantized_stepoff` (the other colour takes no quantized step
wherever such a colour flips with `ToOther`, so it heads for the midpoint) and
`no_rendezvous_fixedUnit_of_field_stepoff`. What is left: the robot on the
point can only step off by a fixed length (or, at every distance, flips
without the range conditions). `proof/reach_check.py` runs the adversary on the
octave tables that only these two theorems refute and checks `HeldR` and
`FlyingK` exactly, the step-offs included. `proof/walk_steer.py` adds the walk below: on
quantized tables it reads the binary digits of `x`, its bad exit fills a set of
positive measure (a quarter of a band in a three-band example), and an
adversary that chooses its reads in flight with a look-ahead avoids it on every
table tried (the 58 three-band tables, 300 four-band ones).

```lean
theorem no_rendezvous_of_field_walk (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hwalk : ∀ κ x y, 0 < x → x ∉ K → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      WalkR A (fun _ => True) (fun _ => True) K κ 0 x 0 (!κ)) :
    ¬ SolvesRendezvousUnitOne δ A
```

Theorem 30(3) of the note: a step-off by lengths of `K`, through a walk. After the handover, the
robot `A` that reached is frozen at `w`, writing `!κ` and owing a move onto `u`,
where the other robot `M` stands with colour `!κ`. The adversary keeps `A`
frozen while `M` reads it (it shows both colours) and **walks**: a flip in place
or a move by a length of `K` keeps `M` in `u + K`, so `A` must not land yet. The
inductive `WalkR A B E K f u w p c` (frozen robot at `w`, leaving `f` and owing a
move onto `u`; walker at `p` with colour `c`; `B` the positions the adversary
uses, `E` the points where an escape may read) says that the walk ends at one of
four exits, each a move by a fraction of `K`, which takes `M` out of `u + K`: `fly` (colour `f` flips by a
fraction other than `0`: `M` takes off, then `A` lands, so they never stand
together, `flyOffSeg`), `launch` (colour `!f` keeps: `M` moves, then `A` takes
off, `held_plus_stepR`), `hold` (`M` ends with colour `f` after a fraction in
`(0, 2)` other than `1`, `f`'s fractions in `[0, 2]`: a held form, by the factor
argument above, `held_minus_stepR`), `escape` (`M` has colour `!f` and some `q`
strictly between `w` and `u` lies at a distance `|q - p|` outside `K` where `!f`
keeps by a fraction of `K`: `A` completes its write and takes off, `M` reads it in
flight at `q` and takes off before `A` lands, `escapeOffSeg`, `escape_stepR`).
`walk_stepR` is the induction on `WalkR`; `WalkR.of_dist` moves the walk from `x`
to any two robots at distance `x`. The exit left out is `!f` flipping and heading
for `A` with no escape open (they would cross with different colours); walks that
never end are left out too, and are what a theorem with steps of shrinking fixed
length still needs. `no_rendezvous_fixedUnit_of_field_walk` is the fixed-unit form.
An escape at once replaces the step-off: `no_rendezvous_of_field_escape` asks, at
each such `x`, for the step-off or for a distance `z < x` outside `K` at which
`!κ` keeps by a fraction of `K`; `no_rendezvous_of_field_stepoff` is its special
case. For quantized octave tables the escape adds nothing: a keep by a fraction
of `K` is then a keep that halves, which recurs at small distances and Lemma 25
refutes.

### Walks that end well outside a null set (`LengthsNull.lean`)

```lean
theorem no_rendezvous_of_field_walk_null (hK : (K : Set ℝ).Countable) {N : Set ℝ}
    (hN : volume N = 0)
    (hent : ∀ κ x, 0 < x → x ∉ K → lamU A κ x ∈ K ∨ x * lamU A κ x ∈ K)
    (hwalk : ∀ κ x y, 0 < x → x ∉ K → x ∉ N → 0 < y → y ∉ K →
      ncU A κ x = !κ → lamU A κ x = 1 → ncU A κ y = !κ → lamU A κ y = 0 →
      WalkR A (fun _ => True) (fun q => ∃ α ∈ K, ∃ β ∈ K, q = α + β * x) K κ 0 x 0 (!κ)) :
    ¬ SolvesRendezvousUnitOne δ A
```

Theorem 30(4) of the note: the walk need only end well at the distances outside
a null set `N` (it may stop at the bad exit, or never stop, on `N`), with its
escapes at points of `K + K x`, as a walk that moves by fractions and lengths of
`K` reaches. The adversary of `LengthsReach.lean` works on any set `B` of
positions with the fields `pick` (a point to read in flight between two
positions, avoiding three classes modulo `K`) and `dest` (destinations stay in
`B`) of `LengthsR`, and closed under halving and quarters
(`no_rendezvous_of_lengthsR'`); there `B` contains an interval
(`pick_of_between`). Here `B` is a countable `K`-subspace `V` with `V ∩ N ⊆ K`,
so every distance outside `K` between two positions avoids `N`. It is spanned
over `K` by points `t₀, t₁, …` (`gen`, `stage`): `tₙ` lies in the `n`-th
interval of an enumeration in which every interval with rational ends recurs,
and `α tₙ + v` avoids `N ∪ K` for every `α ≠ 0` in `K` and `v` in the earlier
span, a null set of exceptions (`exists_avoid`, from
`Real.volume_preimage_mul_left` and `measure_biUnion_null_iff`). A late `tₙ`
between two positions is the point read in flight: a destination
`α tₙ + v` with `α ≠ 0` is outside every class `c + K` with `c` in the earlier
span (`gen_nmem`). `no_rendezvous_fixedUnit_of_field_walk_null` is the fixed-unit
form. On quantized octave tables (`proof/walk_steer.py --endless`, the walk as
an automaton on the binary digits of `x`) walks that never stop occur, at
irrational distances, but always on null sets: of the 58 three-band tables with
a step-off by a length, 12 satisfy the hypothesis of this theorem and not that
of `no_rendezvous_of_field_walk`; the bad exit, when it occurs, has positive
measure.

### The dyadic lattice (`LatticeAll.lean`)

```lean
theorem no_rendezvous_of_lattice_three {d : ℝ} (hd : 0 < d)
    (hL : ∀ γ (n : ℕ), lamU A γ (d / 2 ^ n) = 0 ∨ lamU A γ (d / 2 ^ n) = 1 / 2 ∨
      lamU A γ (d / 2 ^ n) = 1) (hne : ¬ AlternatesAt A d) :
    ¬ SolvesRendezvousUnitOne δ A

theorem no_rendezvous_of_quantized_octaves
    (hent : ∀ κ x, 0 < x → lamU A κ x = 0 ∨ lamU A κ x = 1 / 2 ∨ lamU A κ x = 1 ∨
      x * lamU A κ x = 2 ^ Int.log 2 x ∨ x * lamU A κ x = 2 ^ (Int.log 2 x - 1))
    (hoct : ∀ κ x, 0 < x → lamU A κ x = 0 → lamU A κ (2 ^ Int.log 2 x) = 0) :
    ¬ SolvesRendezvousUnitOne δ A
```

Nothing is assumed at other distances in the first theorem, and the moves need
not recur. `AlternatesAt A d` is the one exception: from some scale `n` on, both
colours flip, one halves and the other reaches, and the halving colour alternates
with `n`. The second theorem applies the first at the powers of 2, where the step
`2 ^ ⌊log₂ x⌋` reaches and its half halves; in the exception no colour stays near
`0`, and `no_rendezvous_of_field_reach_near` applies.

The adversary goes through two forms, both robots idle with one colour at
`d / 2 ^ t` (`Nd`), and one robot idle at `d / 2 ^ t` from the other, frozen in its
write window and owing a move of a given length (`Fz`). `Go E I J`: from every
configuration of `I` the adversary reaches `J`, and each robot of `E` completes a
move. Seven passages, each checked event by event once, compose by `Go.trans`
into six loops. A *walk* is the sequence of steps of the idle robot next to the
frozen one (`Walk`, from `LatticeRelay.lean`); the proof splits on whether some
walk is endless (`Trk`). An endless walk is not a fair execution, so each loop
contains, for each robot, a passage in which that robot completes a move.
`no_rendezvous_of_lattice_moves` is the case where every entry flips, and
`no_rendezvous_of_lattice_stays` the corollary that a colour that stays at
infinitely many scales is enough. `proof/lattice_all.py` replays the loops event by
event, written from the text of the proof and not from the Lean file.

### Special cases on the dyadic lattice (`Lattice.lean` and four other files)

These came before `LatticeAll.lean`, which contains them.

```lean
theorem no_rendezvous_of_lattice {κ : Colour} {d : ℝ} (hd : 0 < d)
    (hH : ∀ n : ℕ, ncU A (!κ) (d / 2 ^ n) = κ ∧ lamU A (!κ) (d / 2 ^ n) = 1 / 2)
    (hK : ∀ n : ℕ, ncU A κ (d / 2 ^ n) = !κ ∧
      (lamU A κ (d / 2 ^ n) = 0 ∨ lamU A κ (d / 2 ^ n) = 1)) :
    ¬ SolvesRendezvousUnitOne δ A
```

Nothing is assumed at other distances. The adversary keeps both robots idle
with colour `κ` at a distance `x = d / 2 ^ n` (`LatIdle`) and runs one of four
rounds, chosen by `κ`'s entries at `x`, `x / 2` and `x / 4`: `roundA` (reaches at
`x`; a crossing, a read in flight at the midpoint, two halvings) and `roundB`
(stays at `x` and `x / 2`) end at distance `x / 4`, `roundC` (stays, reaches,
stays) at `x / 16`, `roundD` (stays, reaches, reaches) at `x / 8`. Each round is
checked event by event (`roundA_ok` ... `roundD_ok`) with the positions
`pt a b t = a + (b - a) * t`. At `x = 1 / 2 ^ n` the step `2^⌊log₂ x⌋` has length
`x` and its half `x / 2`, hence `no_rendezvous_of_lattice_quantized`: if `!κ`
flips with `ToHalf` or the half step and `κ` flips with `Stay`, `ToOther` or the
full step at every power of 2 up to `1`, the algorithm fails. In the same way a
colour that keeps its colour with the half step halves exactly at the powers of
2, so `no_rendezvous_of_keep_halve_nearby` refutes it. With these two, every
quantized octave table with two bands is refuted by a theorem.

`no_rendezvous_of_lattice_halve` (`LatticeHalve.lean`) is the case where colour
`κ` may also flip and halve, as long as it never halves at two consecutive
distances `d / 2 ^ n`, `d / 2 ^ (n + 1)` (`hHH`). The adversary is the same; it
needs fifteen rounds (`roundH0` ... `roundH14`, 20 to 50 events), chosen by a
decision tree on `κ`'s entries at `x`, `x / 2`, `x / 4`, `x / 8`. The file is
generated by `proof/lattice_gen.py`, which finds the rounds by a breadth-first
search and writes each one as a segment with its event-by-event check
(`roundHi_ok`), and the tree as the case analysis; Lean checks all of it. With
two consecutive halvings some windows have no round back to the form, hence
`hHH`. Corollary: `no_rendezvous_of_lattice_halve_quantized`. With three bands
24 quantized tables were then left; their patterns at the powers of 2 mix the
three moves in both colours, and no local invariant of this kind covers that
mixed family (see the note, Section 9.10). `LatticeCycles.lean` takes the four
patterns one by one: `no_rendezvous_of_lattice_period3_SHH_HSO`, `_SHH_HOS`,
`_SOH_HHO`, `_SHO_HOH` (moves of `κ` and `!κ` at `n ≡ 0, 1, 2 mod 3`, every
entry flipping). Each is refuted by one round, from both robots idle with colour
`κ` at a distance `d / 2 ^ (3 * k)` (`LatIdle3`) back to that form at `x / 8` or
`x / 64`. The file is generated by `proof/lattice_cycles.py` (`--check` replays
the rounds). With it, every quantized octave table with up to three bands is
refuted by a theorem. With four bands, 882 classes of tables are left (all
`10^8` tables: `proof/quantized_search.py --m 4 --all`, one minute on eight
cores); at the powers of 2 they show 36 patterns of period 4, up to renaming the
colours and shifting the bands. `LatticeCycles.lean`'s method takes them one by
one in `LatticeCycles4.lean` (`no_rendezvous_of_lattice_period4_*`, named by the
moves of `κ` and `!κ` at `n ≡ 0, 1, 2, 3 mod 4`; invariant `LatIdle4`; rounds of
30 to 110 events back to `x / 16` or `x / 256`), generated by
`proof/lattice_cycles.py --period 4` (`--period 4 --check` replays the rounds).
With it, every quantized octave table with up to four bands is refuted by a
theorem. `proof/lattice_periodic.py` goes on pattern by pattern, without Lean:
every periodic pattern of period at most 10 that a table left by the general
theorems can show at the powers of 2 (every entry flipping, a colour halving at
each scale, a colour that both stays and reaches) admits an infinite sequence of
lattice rounds, so every quantized table with up to ten bands fails, by
computation. The look-ahead needed grows with
the period (5 scales up to period 4, 8 up to period 8, 11 for ten patterns of
period 9 and 21 of period 10), and no fixed window covers every period: the
pattern `P k` of period `2 k + 1`
(`SH (OH)^(k-2) OOH / HO (HO)^(k-2) HHO`, moves of `κ` then `!κ`) needs `2 k + 2`
scales, for `k = 2, …, 5` (`proof/lattice_relay.py --family`). `LatticeRelay.lean`
refutes every `P k` with a round that grows with the pattern, the *double
relay*: both robots head for the midpoint, one lands and *walks* down to the
other, frozen in its write window (it reads its own colour at every scale, halves,
flips in place, and lands when its entry reaches), reads it in flight one scale
below its last step, and the other walks down the same chain. The Lean theorem
`no_rendezvous_of_lattice_relay` takes any moves `Stay`/`ToHalf`/`ToOther` at the
distances `d / 2 ^ n` (`OnLattice`) and any nonempty set of pairs `(c, n)` closed
under double relays (`DRel`); the walk is the inductive predicate `Walk`, and its
segment is built by induction on it. On its own the double relay refutes 26 to
38 % of the patterns of each period from 3 to 10, and with windows of 5 scales all
but 2, 55, 288 and 1 608 of periods 6, 8, 9 and 10 (`proof/lattice_relay.py
--double 10`, every double relay replayed event by event). `proof/lattice_relay.py`
also adds every walk to the round search as one step of any length: with windows
of 8 scales it refutes every pattern up to period 10. `LatticeAll.lean` settles
every number of bands. `proof/lattice_check.py` runs the rounds of the first two lattice
files on random tables (`--halve` for the second) and redoes the round search.

### Moves between the two robots (`Convex.lean`)

`no_rendezvous_of_convex_near` (Theorem 32(1) of the note) contains
`no_rendezvous_threeMoves_near`, `no_rendezvous_of_countable_lengths_near`,
`no_rendezvous_of_field_lengths_near`, `no_rendezvous_of_field_reach_near`,
`no_rendezvous_of_field_stepoff_near` and `no_rendezvous_of_quantized_octaves`. Its
proof does not choose generic points or distances, and no file is generated.

`Fr i κ c y w`: one robot is frozen in its write window, from `κ` to `!κ`, and owes a
move of signed length `w` towards robot `i`, which is idle with colour `c` at distance
`y`. The frozen robot shows both colours, so robot `i` can always read its own. With
`g = y * lamU A c y`, the passages are

| Passage | What happens | New form |
|---|---|---|
| `fr_step` | robot `i` completes a cycle | `Fr i κ (ncU A c y) (y - g) w` |
| `fr_swap` | robot `i` Looks and freezes, the other lands | roles changed, distance `abs (y - w)`, length `g` or `-g` |
| `fr_land` | robot `i` lands on the frozen one, reads it in flight at `z`, freezes | roles changed, colour `!κ`, distance `w`, length `z * lamU A (!κ) z` |
| `fr_escape` | robot `i`, on the frozen robot's destination, reads it in flight at `z` and keeps; the other lands on it, reads it in flight at `z'`, freezes | same roles, colour `!κ`, distance `z * lamU A (!κ) z`, length `z' * lamU A (!κ) z'` |

The adversary is stuck when robot `i` stands on the destination with colour `!κ`,
reaches, and flips at all smaller distances. A state is `Fatal` when both the step and
the swap lead there; a state is `Good` when it is not, the two destinations differ and
robot `i` flips. `prog_good`: from a good state the adversary reaches a good state in
which the frozen robot has completed a move, and so has robot `i` unless the roles
changed. Two applications give a fair loop.

`proof/convex_check.py` replays this adversary event by event, written from the text of
the proof and not from the Lean file, against tables drawn during the run by a hostile
designer.

### No assumption on the moves (`AnyMoves.lean`)

`no_rendezvous_of_no_snare` (Theorem 32(3) of the note): the algorithm fails if each
colour `c` satisfies one of seven conditions.

1. `¬ Plateau A c`: there is no interval in which `c` flips in place at all distances but
   countably many.
2. `(fun x => x * lamU A (!c) x) '' {x | 0 < x ∧ Snare A c x ∧ SoloEndless A (x * lamU A (!c) x, !c)}`
   is countable: at the distances where the snare of `c` is set and the solo run of the
   other colour, from the point where the snare closes, never ends, that point is at
   countably many offsets only (the length `h` by which the other colour moves there).
   Then these offsets lie in `K`, and a bad snare needs `h ∉ K`.
3. Countably many distances aside, `c` flips, and the other colour flips too where `c`
   flips in place.
4. Finitely many lengths only are each taken at uncountably many distances by entries of
   the other colour that change the colour.
5. In every interval `(0, r)`, the entries of the other colour that keep the colour take
   uncountably many lengths of move.
6. In every interval `(p, q)` with `0 ≤ p < q`, the entries of the other colour take
   uncountably many lengths of move.
7. In every interval `(0, r)`, the entries of the other colour take uncountably many
   lengths of move, and, among the offsets `h` of condition 2, those where the other
   colour flips take countably many values only.

`no_rendezvous_of_finite_lengths` (condition 4 for both colours),
`no_rendezvous_of_fractions_or_lengths` (countably many fractions or finitely many
lengths at the entries that change the colour) and `no_rendezvous_of_keep_fractions`
(condition 5 for both colours, with countably many fractions),
`no_rendezvous_of_countable_lengths_any` (condition 6 for both colours, with each length
other than `0` taken at countably many distances) and
`no_rendezvous_of_continuous_lengths` (condition 6 for both colours, with continuous
lengths that are constant on no interval) follow.

The proof fixes one countable subfield `K` of `ℝ`. It contains every length of move at
each of its distances, the distances at which a colour flips, or keeps itself, with a
given length of `K` when they are countably many, and the distances and lengths that are exceptional
for the algorithm (`exc`): those close to which, on one side, the entries of the same kind are
countably many, or take countably many lengths. Then near any distance `e ∉ K`, on either
side, some distance has an entry of the same kind as at `e` and a length that avoids given
classes modulo `K`. So the adversary keeps the differences that matter outside `K`
without knowing anything about the moves.

| Form (`Lv`) | Robot `i` | The other robot |
|---|---|---|
| `fly` | in flight from `s` to `l` with colour `c` | idle at `x` with colour `c`, `x - l ∉ K` |
| `opn` | in its write window at `s`, from `!c` to `c`, owing a move to `l` | the same |
| `nul` | frozen at `u` while it flips `c` in place, no bad snare at this distance | idle at `w` with colour `!c`, `u - w ∉ K` |

A snare is *bad* (`BadSnare`) when the solo run of the other colour from the point where
it closes is *astray* (`Astray`): it never reaches the frozen robot, and wherever it has
its first colour, it stands at a length of `K` from its start and stays or moves by a
length of `K`; and *blind to the flight* (`FlightBlind`): wherever it has its first
colour, no point of the way of the frozen robot is at a distance outside `K` where that
colour moves by a length outside `K` (at the start of the run, where it stands on the
landing point, such a distance is allowed if the colour flips there); and *blind to its
own flights* (`RevBlind`): at each step whose flight shows its first colour and does not
end at its start, no point of that flight is at a distance outside `K` from the start
where that colour moves by a length outside `K`. When the snare closes and the run is
not all three, the run gives the adversary a form (`run_exit'`): it
reaches the frozen robot, which then moves; or it leaves the class of its start modulo
`K`; or it moves by a length outside `K`; or the frozen robot takes off and the running
robot reads it at such a distance (`read_seg`). If the entry there keeps the colour, the
running robot flies off (`s2_keep_at`). If it flips, the running robot freezes on its
way, and the other robot lands next to it with its old colour and runs there by lengths
of `K` up to a flip (`s2_flip_at`). Or the running robot takes off on such a flight, and
the frozen robot completes its move to the start of the run and reads it there, with
the same colour (`s2_rev`): it flies off, or it freezes on its way while the other robot
lands and runs next to it by lengths of `K`.

`lv_step` leads from each form to a form. The one case where reading the flight gives
nothing is `Dead`: a bad snare of `c` is set at the distance of the landing point, and
`c` flips in place at almost all distances that the idle robot can read. Under condition
1, 2, 5, 6 or 7 it does not occur. Under condition 5 the run reads the flight, at its start,
at a distance below the length of the snare where the other colour keeps itself and
moves by a length outside `K`: as `K` is countable, uncountably many lengths include one
outside `K`, taken at a distance outside `K` (`exists_gen_of_image`). Under condition 6
the run, if it comes back to its start, repeats itself, so it repeats a length
(`repeat_of_return`); otherwise it has its first colour again at another offset, and
from there the distances to the way of the frozen robot fill an interval
(`exists_dist_interval`), in which the other colour moves at some distance outside `K`
by a length outside `K`. Under condition 3 the adversary moves the idle robot before the
other one takes off (`walk_K`, `snare_start`). Under condition 4 an astray run repeats a
length of move at a flip of one colour infinitely often (`Astray.repeats`); then the
robots take turns at being frozen at such a phase, while the other one runs along the
same orbit (`no_rendezvous_of_repeat`, in `SoloRuns.lean`). Under condition 7 the other
colour keeps its colour at the start of the run, at all offsets but countably many, which
lie in `K`; it moves there, as `c` reaches there, by a length `g` of `K`; seen from the
start, this first flight is at every distance in `(0, |g|]`, and at one of them, outside
`K`, the other colour moves by a length outside `K` (`not_revBlind_of_keep`).

That adversary is a case of the *swap game* (`no_rendezvous_of_swap`), which needs no
field: one robot is frozen in a window that changes its colour, the other runs alone
next to it and may stop at any entry that changes its colour, unless it stands there on
the destination of the frozen robot; then the frozen robot completes its move and the
roles are exchanged. If the adversary can play this for ever, the algorithm fails. In
the ping-pong (`no_rendezvous_of_ping_pong`) the frozen robot always flips a colour `κ`
in place: from each distance of a set where `κ` flips in place, the solo run of the
other colour comes back with `κ` to a distance of the set. In a solution every play of
the swap game must stop, and it stops only when the running robot changes its colour
on the destination of the frozen robot alone, and heads from there for it, as in a
snare.

`no_rendezvous_of_field_reach'` derives `no_rendezvous_of_field_reach` from this theorem,
as a check: with fractions and lengths in a countable field, the snare is set at
distances of the field only.

### Arbitrary moves (`Zones.lean`, `Uniform.lean`)

For algorithms with other moves the question is open in general: a solution
would need fractions outside `[0, 1]` at arbitrarily small distances
(`Convex.lean`); a colour that flips in place on an interval, whose snare is set, with
an endless solo run after it, with uncountably many lengths `h`, and keeps, while the other
colour, at the entries that change the colour, moves by infinitely many lengths, each at
uncountably many distances, and keeps of the other colour close to `0` by countably
many lengths, and moves of the other colour on some interval by countably many lengths
(`AnyMoves.lean`); no endless play of the swap game
(`SoloRuns.lean`); a length of move used at uncountably many distances, or a fraction
outside `[0, 2)` (`Fractions.lean`); and, if its fractions and lengths come from a
countable field, a colour that, on flipping, both stays and heads for the other
robot at uncountably many distances, where the other colour does not always step
off by a fraction (`Lengths.lean`, `LengthsReach.lean`).
`proof/quantized_search.py` tests the scale-invariant form of such moves (steps
of length `2^⌊log2 x⌋` or half of it, with such a colour) on octave tables:
every table with up to four bands is refuted without `LatticeAll.lean` and
`Convex.lean`, each of which refutes every such table, with any number of bands. These theorems make no assumption on the moves unless
stated. Say that colour `κ`
*flips up to `x`* (`FlipZone A κ x`) if a `κ`-robot reading `κ` flips at every
distance in `(0, x]`.

| Theorem | Hypothesis |
|---|---|
| `no_rendezvous_of_no_halve_flip` (`FixedUnit.lean`) | no entry both flips and heads for the midpoint |
| `no_rendezvous_of_endless_keep_run` | from some distance, a robot alone keeps its colour for ever |
| `no_rendezvous_of_convex_near` (`Convex.lean`) | up to some `X`, every same-colour move has `0 ≤ λ ≤ 1` |
| `no_rendezvous_of_no_snare` (`AnyMoves.lean`) | for each colour: no interval where it flips in place at almost every distance; or its snare, where an endless solo run follows it, closes at countably many offsets `h`; or it almost always flips, and so does the other colour where it flips in place; or the other colour, when it flips, takes finitely many lengths at uncountably many distances; or in every interval `(0, r)` the other colour, where it keeps itself, takes uncountably many lengths; or in every interval `(p, q)` the other colour takes uncountably many lengths; or in every interval `(0, r)` the other colour takes uncountably many lengths, and it flips at countably many of the offsets `h` only |
| `no_rendezvous_of_fractions_or_lengths` (`AnyMoves.lean`) | every entry that changes the colour moves by a fraction from a countable set or by a length from a finite set; the other entries are arbitrary |
| `no_rendezvous_of_keep_fractions` (`AnyMoves.lean`) | each colour keeps itself and moves at uncountably many distances in every interval `(0, r)`, and where it keeps itself it moves by a fraction from a countable set, or stays |
| `no_rendezvous_of_countable_lengths_any` (`AnyMoves.lean`) | each colour takes each length other than `0` at countably many distances and moves at uncountably many distances of every interval; any fractions |
| `no_rendezvous_of_continuous_lengths` (`AnyMoves.lean`) | the length of move of each colour is a continuous function of the distance, constant on no interval; any next colours |
| `no_rendezvous_of_finite_lengths` (`AnyMoves.lean`) | for each colour, finitely many lengths are taken at uncountably many distances by entries that change the colour |
| `no_rendezvous_of_repeat` (`SoloRuns.lean`) | some endless solo run flips one colour with the same length infinitely often |
| `no_rendezvous_of_swap` (`SoloRuns.lean`) | from a start where both robots have a colour that flips at their distance, the swap game goes on for ever |
| `no_rendezvous_of_ping_pong` (`SoloRuns.lean`) | `κ` flips in place on a nonempty set `G`, and from each distance of `G` the solo run of the other colour comes back with `κ` to a distance of `G`, without reaching the frozen robot |
| `no_rendezvous_of_always_flips` (`AnyMoves.lean`) | every same-colour entry flips, countably many distances aside |
| `no_rendezvous_of_rational` (`AnyMoves.lean`) | the poor distances and lengths (`exc`) are rational, a rational distance gives a rational length, and each colour flips at every irrational distance or has no bad snare at one (`Tame`, `Flips` with `K = ℚ`); used by `proof/octave_cegis.cpp` |
| `no_rendezvous_of_flip_zone_reach` (`Rounds.lean`) | whenever `κ` flips up to `x`, `κ` does not head for the other robot at `x` (Theorem 32(2) of the note) |
| `no_rendezvous_of_no_halve_reach` (`Rounds.lean`) | the same hypothesis, asked only where the other colour flips and heads for the midpoint at `2x`; `exists_halve_reach_of_unitOne` states it for a solution |
| `no_rendezvous_of_flip_no_reach` (`Rounds.lean`) | no entry that flips heads for the other robot |
| `no_rendezvous_of_flip_zones` | the earlier form of `no_rendezvous_of_flip_zone_reach`: whenever `κ` flips up to `x`, `κ` does not head for the other robot at `x`, and the other colour does not flip in place at `x` |
| `no_rendezvous_of_convex` | every same-colour move has `0 ≤ λ ≤ 1`, and whenever `κ` flips up to `x`, `κ` does not head for the other robot at `x` (a special case of `no_rendezvous_of_convex_near`) |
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
keep-run). `no_rendezvous_of_flip_zone_reach` (`Rounds.lean`) has the same two ways
out (`flight_go`, `closing_go`) and comes back to `BothIdle` each time. It needs no
hypothesis on the other colour: if the run of cycles brought the robot back onto the
destination, its solo run would come back to its start, which no solution allows
(`repeat_of_return`, `no_rendezvous_of_repeat`).

### What is not covered

- A stricter model in which successive Looks see a robot in flight at
  successive points is not formalised. The keep-and-halve chain is not available
  there, but the adversaries of `Fractions.lean` and `Convex.lean` read each flight
  at most once, so their executions are allowed. `proof/own_colour_search.py
  --monotone` refutes every band table with two or three bands.

- Algorithms with other moves that satisfy none of the hypotheses above. By
  the theorems, such an algorithm moves, at arbitrarily small distances, away from
  the other robot or past it, at some distance `d` one colour flips and heads for the
  midpoint while the other colour flips up to `d/2` and heads for the other robot at
  `d/2`, its same-colour entries depend on the distance, some colour flips in place on an
  interval and has its snare set at uncountably many distances, and some entries keep.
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

Every theorem below except `no_oriented` and `no_oriented_threeMoves` refutes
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
- the keep-and-halve chain changes the side at every round. The `chase`
  macro-step below gives a chain that does not, but it needs the entry on
  intervals, not at single coordinates.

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
| `no_mirror_of_keep_halve_intervals` | `OrientedSteps.lean` | on one side, some colour keeps and heads for the midpoint on intervals arbitrarily close to `0`; nothing else is assumed | a closed set of `chase` macro-steps (below) |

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
`[κ', y']`. It has ten constructors. The first eight consult a fixed number of
entries:

| Step | Entries consulted | What happens |
|---|---|---|
| `sync` | `(κ, y)` does not head for the midpoint | both Look at once, both move |
| `solo` | `(κ, y)` keeps the colour, does not reach | one robot completes a cycle |
| `escape` | `(κ, y)` flips and halves; `(!κ, θ·y/2)` keeps and moves | both head for the midpoint; the first to land sees the other **in flight**, keeps its colour and steps off |
| `window` | `(κ, y)` flips and halves; `(!κ, y/2)` flips, not reaching; then `κ` flips again | the first to land completes a cycle inside the other's write window, and Looks again |
| `stagger` | `(κ, y)` flips and reaches; `(!κ, -θ·y)` and `(!κ, -y)` flip | both head for each other's place; the first to land reads the other **in flight** on its way out, the other reads the first inside its window: two different coordinates, so two midpoint moves no longer collide |
| `hop` | `(κ, y)` keeps and reaches; `(κ, -θ·y)` and `(κ, -y)` flip | the same after two moves that keep the colour |
| `chase` | `(κ, y)` keeps, with fraction `λ`; `(κ, θ·y)` keeps, with fraction `μ` | one robot takes off; the other sees it **in flight** from its own place and takes off too; both land, at the coordinate `(1 - λ - μ·θ)·y` |
| `follow` | `(κ, y)` gives the colour `ν` and the fraction `λ`; `(ν, θ·y)` keeps, with fraction `μ` | both Look; one completes its move, the other takes off; the first sees it **in flight**, keeps its colour and moves; the other lands, at the coordinate `(1 - 2λ - μ·θ)·y` |

`θ ∈ (0, 1]` is the adversary's choice of where a robot is seen in flight; in
`chase`, `1 - λ ≤ θ ≤ 1` and `θ ≠ 0`, since the flight goes from the coordinate
`y` to `(1 - λ)·y`; in `follow`, `1 - 2λ ≤ θ ≤ 1 - λ` and `θ ≠ 0`. The
fractions are arbitrary reals: nothing here is specific to the three moves.

`follow` with `λ = 1/2` is `escape`, without the hypothesis that the first
entry flips. With `λ = 1` both robots head for each other's place, and the
first to land sees the other leave and follows it; if it reaches the point
where it saw it, the robots end at the distance `(1 - |θ|)·|y|`. This is the
step that the last two-band tables needed (below).

**Flight runs** (`OrientedRuns.lean`). The last two constructors, `flySolo`
and `flySync`, let the adversary Look at one flight as often as it likes.
Write `⟨κ; s → t⟩` for a configuration in which one robot is in flight and the
other is idle, both with colour `κ`, the idle robot seeing the flight go from
the coordinate `s` to the coordinate `t ≠ s`. `FRun A κ s t κ' y'` says that
from `⟨κ; s → t⟩` the adversary can reach `[κ', y']`:

| Constructor | Hypotheses | What happens | Then |
|---|---|---|---|
| `land` | `t ≠ 0` | the flying robot lands | `[κ, t]` |
| `keep` | `c ≠ 0` between `s` and `t`; `(κ, c)` keeps, with fraction `μ` | the idle robot sees the other at `c` and completes a cycle | a run from `⟨κ; s - μ·c → t - μ·c⟩` |
| `flipA` | `c` as above; `t ≠ 0`; `(κ, c)` and `(κ, t)` flip, with fractions `μ` and `λ ≠ 0` | the idle robot sees the other at `c`; the other lands and sees the first at `t`, before it begins its write; the first completes its move and the second takes off again | a run from `⟨!κ; t - μ·c → (1 - λ)·t - μ·c⟩` |
| `flipB` | the same, with `μ ≠ 0` instead of `λ ≠ 0` | the same two Looks; the second completes its move and the first takes off | a run from `⟨!κ; (1 - λ)·t → (1 - λ)·t - μ·c⟩` |

`MStep.flySync` starts a run after both robots have Looked and one has
completed its move: from `[κ, y]`, with `(κ, y)` giving the colour `ν` and the
fraction `λ ≠ 0`, a run from `⟨ν; (1 - λ)·y → (1 - 2λ)·y⟩`. `MStep.flySolo`
starts one when a single robot has taken off: if `(κ, y)` keeps, a run from
`⟨κ; y → (1 - λ)·y⟩`. `frun_seg` realises a run by a segment, by induction,
whichever robot is in flight.

With `λ ≠ 0`, `sync` and `solo` are a launch and a landing; `follow` (hence
`escape`) and `chase` are a launch, one `keep` and a landing; `stagger` and
`hop` are a launch, one flip and a landing, unless their last two entries both
stay. So, `window` apart and up to these exceptions, the first eight
constructors are flight steps with at most one Look at the flight. No Look of a flight run reads a light
during a write: `window` is the only macro-step that uses regular lights.

```lean
theorem no_mirror_of_closed (G : Colour → ℝ → Prop) (h0 : ∃ κ y, y ≠ 0 ∧ G κ y)
    (hstep : ∀ κ y, y ≠ 0 → G κ y → ∃ κ' y', G κ' y' ∧ MStep A κ y κ' y') :
    ¬ SolvesRendezvousMirror δ A
```

If some non-empty set of pairs `(κ, y)` is closed under macro-steps, the
algorithm fails. `mstep_seg` realises each step by an explicit segment
(`staggerO` and `hopO` are twenty events long, `chaseO` ten, `followO`
fifteen).

**The keep-and-halve chain.** When both fractions are `1/2`, `chase` leads from
`[κ, y]` to `[κ, (1 - θ)·y/2]`, with `1/2 ≤ θ < 1`: the colour and the side are
kept. In `escape`, and in the chain of `Chains.lean`, the reader has landed on
the midpoint and sees the flight from there, so the robots end on swapped
sides. Here the reader has not moved yet. The adversary chooses `θ` among the
coordinates `θ·y` where `κ` keeps and halves. To bring the robots as close as
it likes it needs such coordinates just below `y`, hence an interval:

```lean
theorem no_mirror_of_keep_halve_intervals {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Colour}
    (h : ∀ ε, 0 < ε → ∃ u v, 0 < u ∧ u < v ∧ v ≤ ε ∧
      ∀ x, u ≤ x → x ≤ v → ncU A κ (σ * x) = κ ∧ lamU A κ (σ * x) = 1 / 2) :
    ¬ SolvesRendezvousMirror δ A

theorem no_mirror_of_keep_halve_scaling {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {κ : Colour}
    {q u v : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 < u) (huv : u < v)
    (hper : ∀ x, 0 < x → ncU A κ (σ * (q * x)) = ncU A κ (σ * x) ∧
      lamU A κ (σ * (q * x)) = lamU A κ (σ * x))
    (hK : ∀ x, u ≤ x → x ≤ v → ncU A κ (σ * x) = κ ∧ lamU A κ (σ * x) = 1 / 2) :
    ¬ SolvesRendezvousMirror δ A
```

The closed set is the set of `[κ, σ·v]` where `v` is the upper end of an
interval of such entries. Nothing is assumed about the other entries, not even
the three moves. The second theorem is the case of entries that repeat under a
scaling by `q`: one interval is enough. A table indexed by the octave of the
distance modulo `m` repeats with `q = 1 / 2 ^ m` and is constant on each
octave, so it fails as soon as one of its entries keeps and halves.
`no_fixedFrame_of_keep_halve_intervals` restates the first theorem for
`SolvesRendezvousFixedFrame`.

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
side. It can always avoid it: this is `flight_game`, in "Around the traps"
below.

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

### Rules that read the side only, any moves (`OrientedSideAny.lean`)

```lean
theorem no_mirror_of_side_only (hside : SideOnly A) : ¬ SolvesRendezvousMirror δ A
```

The hypothesis on the moves is gone: `lamU A κ y` is any real number, negative
(the robot moves away), between `0` and `1`, or beyond `1` (it passes the
other robot). An entry is of one of eight kinds (`Zone`, `InZone`):

| Kind | Colour | Fraction `λ` |
|---|---|---|
| `Ks` | keeps | `λ < 1` |
| `Kx` | keeps | `1 ≤ λ` |
| `Fn` | flips | `λ < 0` |
| `F0` | flips | `λ = 0` |
| `Fp` | flips | `0 < λ < 1 / 2` |
| `FH` | flips | `λ = 1 / 2` |
| `Fq` | flips | `1 / 2 < λ < 1` |
| `Fx` | flips | `1 ≤ λ` |

The graph `zedge T` on the nodes (colour, side) has these edges, from the node
`(κ, s)`; `!κ` is the other colour and `!s` the other side:

| Entry `(κ, s)` | Edge to | Provided that | Lemma |
|---|---|---|---|
| `Ks` | `(κ, s)` | | `zs_solo` |
| `Kx` | `(κ, !s)` | | `zs_sync_gt` |
| `Kx` | `(!κ, !s)` | `(κ, !s)` is `FH` | `fly_half` |
| `Fn`, `F0`, `Fp` | `(!κ, s)` | | `zs_sync_lt` |
| `Fn` | `(κ, s)` | `(!κ, s)` is `FH` | `fly_takeoff` |
| `Fp` | `(!κ, !s)` | `(!κ, s)` and `(κ, !s)` are `FH` | `fly_twice` |
| `FH` | `(!κ, !s)` | `(!κ, s)` is `Fp` or `FH` | `zs_window` |
| `Fq`, `Fx` | `(!κ, !s)` | | `zs_sync_gt` |
| `Fq`, `Fx` | `(κ, !s)` | `(!κ, !s)` is `FH` | `fly_half` |

The three `fly_` lemmas are `MStep.flySync` with a flight run in which every
Look reads an entry that flips and heads for the midpoint. Write `s₀ = (1 - λ)·y`
and `t₀ = (1 - 2λ)·y` for the two ends of the flight.

- `fly_takeoff` (`λ < 0`): one `flipA`, the Look at `c = s₀`; lands at
  `-(λ / 2)·y`, on the same side.
- `fly_half` (`λ > 1 / 2`): one `flipA`, the Look at `c = t₀ / 2`; lands at
  `t₀ / 4`, on the other side.
- `fly_twice` (`0 < λ < 1 / 2`): a `flipA` with the Look at `(1 + λ)·t₀`, then
  a second one with the Look at half the new landing coordinate; lands at
  `-(λ / 8)·t₀`, on the other side.

`zedge_sound` turns each edge into a macro-step, `zcoveredB` computes whether
some non-empty set of nodes is closed or the relay on one side applies
(`no_mirror_of_stay_halve_side`: one colour is `F0` and the other `Fp`, `FH` or
`Fq` on the same side), and `zcover` proves that it is true for the
`8 ^ 4 = 4096` tables of kinds, by evaluation in the kernel (with a raised
`maxHeartbeats`; no `native_decide`). 3948 tables have a closed set and the
other 148 fall under the relay.

`proof/side_only_check.py` repeats the enumeration and replays every edge,
with exact arithmetic, on random tables of each kind.

### Fixed orientation, free units (`OrientedOnly.lean`)

`SolvesRendezvousOriented`: each robot keeps the orientation of its frame; the
adversary still chooses the unit and the origin at every Look. It sits between
`SolvesRendezvous` and `SolvesRendezvousFixedFrame`. In this model distances
carry no information, so every algorithm acts like a table with four
same-colour entries, those at the coordinates `1` and `-1`.

```lean
theorem no_oriented : ¬ SolvesRendezvousOriented δ A
```

No hypothesis on `A`: with a fixed orientation and free units no algorithm
solves rendezvous. Since `SolvesRendezvous` implies `SolvesRendezvousOriented`
(`SolvesRendezvous.oriented`), this contains the main theorem.
`no_oriented_threeMoves` is the earlier special case in which the four entries
use the fractions `0`, `1 / 2` and `1`.

The proof reduces to `no_mirror_of_side_only` through `scaleFree A`, the algorithm
that rescales its snapshot so that the other robot stands at distance `1`. A
Look of `scaleFree A` in a frame of scale `±1` computes what `A` computes in
the frame with the same orientation and the distance as unit
(`after_rescale`).

### Fractions or lengths from a countable field, fixed frames (`OrientedLengths.lean`)

```lean
theorem no_mirror_of_field_lengths_near (hX : 0 < X) (hK : (K : Set ℝ).Countable)
    (hunit : ∀ κ y, y ≠ 0 → |y| ≤ X → 0 ≤ lamU A κ y ∧ lamU A κ y ≤ 1)
    (hent : ∀ κ y, y ≠ 0 → |y| ≤ X →
      (lamU A κ y ∈ K ∧ lamU A κ y ≠ 1) ∨ y * lamU A κ y ∈ K) :
    ¬ SolvesRendezvousMirror δ A

theorem no_mirror_of_field_lengths (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ y, y ≠ 0 → (lamU A κ y ∈ K ∧ lamU A κ y ≠ 1) ∨ y * lamU A κ y ∈ K) :
    ¬ SolvesRendezvousMirror δ A
```

Theorem 65 of the note: `no_rendezvous_of_field_lengths` (`Lengths.lean`) for
fixed frames. At each signed coordinate `y`, a robot that reads its own colour
moves by a fraction of the way that lies in `K` and is not `1`, or by a
displacement `y * λ(y)`, in its own frame, that lies in `K`; which of the two,
its value and the next colour may depend on the colour, the distance and the
side. Steps of fixed length are such moves, and the global version puts no
condition on the range of the fractions. No search, no trap hypothesis, and only
the three standard axioms.

The adversary is that of `Lengths.lean`, with `co j u w` in place of `|u - w|`.
Genericity does not see the side: `co j a b = ± (a - b)`, so it lies outside
`K` exactly when `a - b` does, and the move of robot `j` in global coordinates
is `sg j * (y * λ(y))` (`LengthsO.bad_countable` reads the robot in flight at
`w + sg j * y`). The handover at a stay compares two destinations computed from
one entry, because both robots see each other at the same signed coordinate
(`co_other`), exactly as with fixed units. What `Lengths.lean` takes from
the fixed-unit corollaries holds with fixed frames: no entry keeps and stays
(`no_mirror_of_keep_stay`), and keep-runs from generic coordinates end
(`reachO_of_closed`: they stay generic, so no entry on them keeps and reaches,
and an endless one is an endless simple run). No move reaches, so the
crossing, which needs a free orientation, never occurs. The hypotheses the
adversary uses are the structure `LengthsO`; the invariant is `LiveKO`
(`HeldKO`, and `FlyingK` of `Lengths.lean`); the keep-runs are `KeepRunO`; the
new segments are `readO` and `keepOffO`.

Corollaries: `no_mirror_of_rational_lengths_near`, `no_mirror_of_rational_lengths`,
`no_mirror_of_quantized` (`Stay`, `ToHalf`, moves of length `2^⌊log₂ |y|⌋` or
half of it towards the other robot), and the fixed-frame versions
`no_fixedFrame_of_field_lengths_near` and `no_fixedFrame_of_field_lengths`.
What this leaves out is again `ToOther` at coordinates outside `K`; the next
file allows it.

### Fixed lengths and `ToOther`, fixed frames (`OrientedLengthsReach.lean`)

```lean
theorem no_mirror_of_field_stepoff (hK : (K : Set ℝ).Countable)
    (hent : ∀ κ y, y ∉ K → lamU A κ y ∈ K ∨ y * lamU A κ y ∈ K)
    (hstep : ∀ κ y y', y ∉ K → y' ∉ K →
      ncU A κ y = !κ → lamU A κ y = 1 → ncU A κ y' = !κ → lamU A κ y' = 0 →
      lamU A (!κ) y ∈ K ∧ (ncU A (!κ) y = κ → lamU A (!κ) y = 0 ∨
        (0 < lamU A (!κ) y ∧ lamU A (!κ) y < 2 ∧ lamU A (!κ) y ≠ 1 ∧
        (∀ z, z ∉ K → lamU A κ z ∈ K → 0 ≤ lamU A κ z ∧ lamU A κ z ≤ 2) ∧
        ∀ z, z ∉ K → ncU A κ z = κ → lamU A κ z ≠ 1))) :
    ¬ SolvesRendezvousMirror δ A
```

Theorem 66 of the note: `no_rendezvous_of_field_stepoff` (`LengthsReach.lean`)
for fixed frames, with two differences where the robot that steps off flips.
Without `no_rendezvous_of_stay_or_reach_at` (a swap now leads to `-y`), `s ≠ 1`
is a hypothesis; but `s = 0` is allowed: the robot, now of colour `κ`, reads the
frozen robot again at the same coordinate, the entry that sent that robot there,
and the two cross (`held_sminus_stepRO`). And, if `s ≠ 0`, the colour `κ` that
flips both ways has no entry that keeps the colour and heads exactly for the
other robot ("keep-and-reach") at a coordinate outside `K` (`NoKRO`, the last
conjunct). With fixed units keep-and-reach entries are
refuted by `reach_noSR_of_solves` (a synchronous step there swaps the robots,
and the swap repeats); with mirror frames the robots then see each other at
`-y`, and nothing excludes them. The adversary handles them with new steps:

* the restart in `flying_stepRO` also applies when the landing robot's keep-run
  ends at a keep-and-reach entry: it lands, runs it, and the two cross
  (`crossKRO`);
* in `held_s_stepRO` (the frozen robot owes no move, the active robot has the
  colour it writes): at a keep-and-reach entry the frozen robot completes
  (`stayO`) and the two cross; when the active robot halves and the keep-run
  from the midpoint would end at a keep-and-reach entry, the halving route: both
  Look and halve, one lands on the midpoint, runs its keep-run onto the other,
  which is still writing (`cycleKRO_ok`), and that one takes off
  (`launch_on_ok`);
* a step-off that keeps and reaches swaps the robots (`crossPreKO`, in
  `held_sminus_stepRO`);
* at the start, keep-and-reach leads to a crossing.

`HeldRO` records that a keep-run of the frozen robot's leaving colour, towards
it, ends at an entry that flips. The only case left is a step-off that flips and
moves, followed by a keep-run ending at a keep-and-reach entry; `NoKRO` excludes it
(`LengthsRO.keepRun_flip`, used in `od_leaveRO`).

The rest carries over. The crossing (`crossing_stepRO`, segment `crossPreO`)
needs the robot that stands still to read the entry that sent the other robot
towards it; with mirror frames both see each other at the same signed
coordinate, so the three places that cross (the restart in `flying_stepRO`,
the handover then crossing in `held_s_stepRO`, and `start_liveRO`) rewrite the
coordinate by `co_other`. The step-off (`od_leaveRO`) is read at the coordinate
at which the frozen robot read its `ToOther` entry, again by `co_other`, so the
condition `StepOffO` and the record `StayRec` name signed coordinates. Keep-runs
from generic coordinates end, at an entry that flips or at a keep-and-reach
entry (`ReachKO`), by `reachKO_of_closed`. The
hypotheses are the structure `LengthsRO`; the invariant is `LiveRO` (`HeldRO`,
and `FlyingK` of `Lengths.lean`).

Variants: `no_mirror_of_field_stepoff_near` (fractions in `[0, 1]` at small
distances), `no_mirror_of_field_reach(_near)` (no colour flips both in place and
with `ToOther`, so no step-off is needed, and nothing is assumed about
keep-and-reach entries), `no_mirror_of_rational_reach`,
`no_mirror_of_rational_stepoff`, `no_mirror_of_quantized_reach`,
`no_mirror_of_quantized_stepoff`, and the fixed-frame versions
`no_fixedFrame_of_field_reach`, `no_fixedFrame_of_field_stepoff`. All use the
three standard axioms only. `proof/oreach_check.py` runs this adversary, event
by event, on octave tables with keep-and-reach entries and checks `HeldRO` and
`FlyingK` exactly; without `NoKRO` it stops only after a step-off that flips and
moves.

### What is open with fixed frames

With the three moves nothing: `no_fixedFrame_threeMoves` (see "Around the
traps" below). For fractions in `[0, 1]` whose displacements take each nonzero
value countably often, a solution needs traps at arbitrarily small distances
(`no_fixedFrame_free_of_no_trap`), and it fails with traps too
(`no_fixedFrame_free`, Theorem 63 of the note, with one case run as compiled
code; see "Every fraction at once" below). For fractions other than `1` and
displacements from a countable field, whatever their range, nothing either:
`no_fixedFrame_of_field_lengths`; with `ToOther` too, under the step-off
condition of the fixed-unit case, plus, where the robot that steps off flips,
`s ≠ 1` and, if `s ≠ 0`, `NoKRO`: `no_fixedFrame_of_field_stepoff`. For other moves, with rules that read
**both** the side and the distance, the question is open.

The searches of this section were made before that theorem and do not depend
on it. They concern the three-move tables with a trap, the only ones that
`no_mirror_of_no_trap` leaves.

`proof/own_colour_search.py --sides --classify` counts which theorem covers
each three-move table that reads the colour, the side and one of two distance
bands (the theorems are tried in this order; for the closed sets the script
searches for a cycle of macro-steps, with `θ` in a fixed list, and then with
flight runs of at most three `keep`, `flipA` or `flipB` steps):

| | two bands and side |
|---|---:|
| endless simple run | 1 550 991 |
| `no_mirror_of_convex` | 5 649 |
| `no_mirror_of_flip_move_zone` | 80 |
| `no_mirror_of_no_bad_pair` | 64 240 |
| `no_mirror_of_no_trap`, with a bad pair | 56 704 |
| `no_mirror_of_stay_halve_side` | 16 |
| `no_mirror_of_keep_halve_scaling`, an entry that keeps and halves | 1 360 |
| `no_mirror_of_closed`, a closed set found | 576 |
| not covered | 0 |
| all tables | 1 679 616 |

So every table with two bands is covered. The last to be covered were 40
tables, in 5 classes up to exchanging the colours, exchanging the sides and
shifting the bands. Each has a side on which every entry flips, with a bad
pair in one band and both colours reaching in the other. On the other side
some entry keeps the colour, and every entry that keeps it reaches the other
robot. Their closed sets alternate a `hop`, from that entry to the side of the
trap, and a `follow`, back from the band in which both colours reach. Before
the `follow` step these 40 tables were uncovered; before the `chase` step and
`no_mirror_of_keep_halve_scaling`, 256 tables, in 32 classes; before
`OrientedFlight.lean`, 12 120 tables; and before `OrientedSteps.lean`,
122 896. For the tables of the row "a closed set found", the closed set comes
from the script: Lean proves the criterion, not each table.

`proof/own_colour_search.py --sides` refutes every one of the 1 679 616 tables
by exploration.

With three bands (6^12 = 2 176 782 336 tables) the answer is exhaustive too,
thanks to `no_mirror_of_no_trap`: only the tables with a trap are left. Up to
exchanging the colours, exchanging the sides and shifting the bands there are
110 592 of them, not counting those with an entry that keeps and stays or with
both colours staying in one band on one side. 71 032 have an endless simple
run, and `proof/own_colour_search.py --m 3 --sides --traps` refutes each of
the other 39 560 by exploration (4 h 35 min on a busy 8-core laptop; the final
checkpoint is `results/trap-tables-m3.json`). So every table with one, two or
three bands is refuted by the explorer. No counter-example is known. That is
evidence, not proof.

The Lean theorems now reach all these tables too.
`proof/own_colour_search.py --m 3 --sides --traps --classify` (7 seconds on 8
cores) classifies the 39 560 tables: 33 560 have an entry that keeps and
halves (`no_mirror_of_keep_halve_scaling`), the relay on one side applies to
16, and the script finds a closed set for the other 5 984: for 5 862 with the
first eight macro-steps, and for 122 with flight runs (20 with one `keep` or
flip step, 102 with two). So no table with one, two or three bands is left uncovered. For
the 5 984 tables, as for the 576 with two bands, the closed set comes from the
script: Lean proves the criterion and every step, not each closed set.

With four bands there are 21 233 664 tables with a trap, counted in the same
way, and `proof/own_colour_search.py --m 4 --sides --traps --classify`
classifies them all (13 minutes on 8 cores; `--checkpoint FILE` makes the run
resumable):

| | four bands and side, tables with a trap |
|---|---:|
| endless simple run | 15 349 184 |
| `no_mirror_of_keep_halve_scaling` | 5 404 480 |
| `no_mirror_of_stay_halve_side` | 128 |
| closed set, first eight macro-steps | 478 087 |
| closed set, flight runs with one `keep` or flip step | 935 |
| closed set, flight runs with two | 849 |
| closed set, flight runs with three | 1 |
| not covered | 0 |

So no table with up to four bands is left uncovered; for the 479 872 tables
with a closed set, it comes from the script. One table needs a flight run
with three steps. With `b = ⌊log₂ |y|⌋ mod 4`: White flips in place, except at
`y < 0` with `b = 3`, where it flips and reaches; Black always flips, at
`y > 0` it reaches if `b = 0` and halves otherwise, and at `y < 0` it halves
if `b = 0` and reaches otherwise. Its closed set is `{(B, 9/8 · 16⁻ⁿ)}`:
`flySync` from `[B, 9/8]` starts the run `⟨W; 0 → -9/8⟩`; `flipB` at
`c = -3/64`, `flipA` at `c = -9/8` and `flipB` at `c = -3/64` lead to
`⟨B; -9/8 → -69/64⟩`, `⟨W; -33/64 → 3/128⟩` and `⟨B; 3/128 → 9/128⟩`, which
lands at `[B, 9/128]`.

`--sample N` draws trap tables at random instead of enumerating them, and
`--hard` only those with no endless simple run and no entry that keeps and
halves.

With five bands there are 4 076 863 488 tables with a trap, too many to take
one by one. `proof/trap_cover.py` covers them with **patterns**. A refutation
reads few entries of a table (the nodes of a simple run, one entry that keeps
and halves, one side for the relay, or the entries that the steps of a cycle
consult), and every table with the same entries is refuted by the same
argument. The script walks the tables depth first, one band at a time; each
time it reaches a table that no earlier pattern covers, it classifies it and
records the entries read.

| bands | tables with a trap | patterns | time, one core |
|---|---:|---:|---:|
| 2 | 576 | 29 | under a second |
| 3 | 110 592 | 113 | 3 seconds |
| 4 | 21 233 664 | 559 | 30 seconds |
| 5 | 4 076 863 488 | 2 336 | 5 minutes |

With five bands the 2 336 patterns are 33 simple runs, 10 entries that keep
and halve, one relay, 1 590 cycles of the first eight macro-steps and 702
cycles with flight runs. Two of these need a finer choice of `θ` and of the
coordinates at which a flight is read than the classifier makes; the script
tries that choice, and then longer flight runs, when the classifier's search
fails. `--verify N` draws `N` random tables from each pattern and classifies
them from scratch (three per pattern with five bands: none fails), and
`own_colour_search.py --m 5 --sides --traps --classify --sample 300000 --seed 4`
classifies 300 000 random five-band tables one by one, leaving none. So no
table with up to five bands is left uncovered. Nothing has been run with six
bands or more.

### Around the traps: the flight game (`FlightGame*.lean`)

Write `⟨κ; s → t⟩` for a flight, as above, with `t ≠ 0`. Call it *doomed* if
there is a trap at `t` with toggling colour `κ` and the entry `(κ, c)` flips
and stays at every coordinate `c ≠ 0` between `s` and `t` (`Doomed`): whatever
the idle robot reads, it flips in place, and the other robot lands on the
trap. A flight that starts at the coordinate `0` is never doomed.

**`flight_game`.** Take a three-move algorithm with no entry that keeps and
stays and no coordinate where both colours stay (`ThreeZone`), and a flight
`⟨κ; s → t⟩` that is not doomed. Suppose that, if there is a trap at `t` with
toggling colour `κ`, every entry on the side of `t` flips. Then the adversary
reaches (`GameStep`)

1. both robots idle at a coordinate with no bad pair, at an entry that does
   not flip and halve; or
2. another flight that is not doomed, the robot that is idle at the end having
   completed a cycle.

In both cases the robot that was in flight has landed.

**`no_mirror_threeMoves`.** No three-move algorithm solves rendezvous with
fixed frames. A solution has a trap at arbitrarily small distances
(`no_mirror_of_no_trap`). Near `0` each side has only entries that flip, or
has no trap (`TrapSide`). At a trap `y` both colours reach at `y / 2`, and the
flight that both robots start there goes from `0` to `-y / 2`: it is not
doomed (`not_doomed_launch`). From case 1 a flight starts at `0`, or at an
entry that keeps and halves (`idle_take_off`), and neither is doomed. So the
adversary goes from one such flight to the next for ever (`flight_next`,
`flight_steps`).

**How `flight_game` is proved.** The case analysis has two real parameters,
the start of the flight and one coordinate named by the hypothesis, and is
too long to write by hand. It is found by a search and checked by the kernel.

- `proof/flight_cert.py` writes the analysis as *proof trees* (`FG.Tree`): a
  case on the kind of one entry; a path of the adversary to a flight, which
  either is not doomed or adds seven facts about the table; a path to both
  robots idle as in case 1; a contradiction between two facts. A *cover*
  (`FG.Cover`) cuts a region of parameters along the zero set of an affine
  form until one tree applies.
- `FlightGameCheck.lean` defines a checker, `FG.checkCover`, by computable
  definitions. It never decides a comparison by itself: `f > 0` on a region
  comes with multipliers that write `f` as a nonnegative constant plus a
  positive combination of the forms that define the region.
- `FlightGameSound.lean` proves `FG.cover_sound`: a cover that the checker
  accepts gives the outcome `GameStep`, at every point of its region and for
  every algorithm that satisfies the hypotheses of its family. The paths are
  executions of the model, by the four segment lemmas of `FlightGame.lean`
  (`gAdv_ok`, `gComp_ok`, `gLand_ok`, `gLook_ok`).
- `FlightGameCert.lean` is generated: 20 covers with 106 trees (2 205 nodes,
  2 429 Looks, 15 385 certificates of comparisons), each with the statement
  `checkCover … = true`, proved by `decide +kernel` in 40 seconds.
- `FlightGameMain.lean` splits the flights that are not doomed into eight
  families, by the entries at `t` and `t / 2`, and applies `FG.cover_sound`.

Nothing about the scripts is assumed: a wrong tree would be rejected by the
checker. To regenerate the trees:

```
python3 proof/flight_cert.py --lean lean/RegularLights/FlightGameCert.lean
```

**The search.** `proof/flight_game.py` plays a game from `⟨W; s → 1⟩`.
The designer chooses each entry the first time a Look needs it. It must
declare doomed every flight, with the progress of case 2, that the adversary
can reach; a declaration fixes four entries and constrains two ranges of
coordinates. The adversary wins when it reaches case 1, or when a declaration
contradicts the entries or an earlier declaration. The search is exhaustive
on the designer's side. Coordinates are symbolic, affine forms in the start
`s` and in a coordinate `c` given by the hypothesis; a comparison whose
outcome depends on the parameters cuts the region of parameters in three, and
the game is played again on each part.

| hypothesis on the table | parameters | regions | Looks |
|---|---|---:|---:|
| `(W, 1)` keeps or reaches, or flips and stays while `(B, 1)` keeps or reaches | `s` | 4 | 0 |
| `(W, 1)` flips and halves | `s` | 194 | 4 |
| bad pair at `1`, `(W, 1/2)` does not flip and reach | `s` | 296 | 6 |
| bad pair at `1`, `(W, 1/2)` flips and reaches, `(B, 1/2)` does not | `s` | 168 | 6 |
| bad pair at `1`, both flip and reach at `1/2`, `W` keeps at `c` in `(0, 1/2)` | `s`, `c` | 1 496 | 5 |
| the same with `B` keeping at `c` | `s`, `c` | 1 744 | 5 |
| trap at `1`, `(W, c)` does not flip and stay, `c` on the path, every entry at `y > 0` flips | `s`, `c` | 1 354 | 4 |
| all | | 5 256 | 6 |

The adversary wins on every region (two and a half minutes on eight cores).
Checks: `--sample 400` plays the same games at 2 596 random rational points,
all won; `--replay` expands 1 328 681 Looks of the game's model into events
of `own_colour_search.successors`, with no failure and no gathered
configuration; `--bands` searches from 15 928 flights that are not doomed in
275 band tables, and `--pieces 400` from 21 822 such flights in 400 tables
that are not periodic (21 735 with `--seed 2`), all won in at most six Looks.

**The last hypothesis is needed** (`--corner`). With a trap at `t` and
toggling colour `κ`, let `(κ, 2t)` keep and halve, `κ` flip in place strictly
between `t` and `2t`, and flip strictly between `t / 2` and `t`. The flight
`⟨κ; 2t → t⟩` is not doomed, and it is lost: if the idle robot reads the other
at `2t` it heads for the point where the other lands, and whichever robot
arrives first can only flip. So "every flight that is not doomed is live" is
false in general, and true where each side has only flips or has no trap.

`proof/lost_flights.py`, written earlier, decides flights of band tables with
the explorer:

| bands | tables | flights | doomed, all lost | not doomed, all live |
|---|---:|---:|---:|---:|
| 2 | 75 | 9 000 | 81 | 8 919 |
| 3 | 160 | 16 000 | 68 | 15 932 |
| 4 | 240 | 19 200 | 60 | 19 140 |

These tests and the search came before the Lean proof, and are not needed
for it.

**More fractions (not in Lean).** `proof/flight_fractions.py` plays the same
game with a finite set of fractions in `[0, 1]`, and checks its proof trees
with the checker of `flight_cert.py`. For the sets `0, 1/3, 1/2, 1`,
`0, 1/4, 1/2, 1`, `0, 1/2, 2/3, 1` and `0, 1/2, 3/4, 1` every real start is
covered (about 300 regions and 15 000 to 27 000 nodes each), which gives the
impossibility for these four sets by the argument of `no_mirror_threeMoves`.
Three things differ from the three moves: the hypothesis on the sides
(`TrapSide`) is needed for every flight; both robots idle at an entry that
flips with a new fraction is not an outcome; and the adversary must read a
robot in flight where an entry is known to keep (with `1/3`, at a third of a
bad pair's coordinate).

**Every fraction at once (in Lean; one case by `native_decide`).** `proof/flight_free.py` describes an
entry by its displacement (fraction times coordinate) and gives each entry
that the game meets its own real parameter. Every coordinate is then an affine
form in these parameters, so one proof tree holds for every fraction in
`[0, 1]`: it cases on keep or flip, and cuts the space of parameters by
hyperplanes. Signs on a region are decided exactly (Farkas, a rational
simplex), and a last pass checks each tree again without searching.

- With the three moves only (`--three`) it covers the families of
  `flight_game` again.
- For arbitrary fractions the statement of `flight_game` is false. The search
  finds a *funnel*: a colour that flips with the displacement `t/2` on the
  whole path of a flight landing at `t` on an entry that flips and halves
  sends the idle robot to the midpoint wherever it reads; both robots then
  head for one point, and the table can make that lost. This is the
  fixed-length difficulty of the fixed-units section.
- For arbitrary fractions, the flights that are not doomed and do not land on
  an entry that flips with a fraction strictly between 0 and 1 are all won
  (164 families, 514 cuts, 3 770 nodes).
- With the hypothesis of `no_rendezvous_of_countable_lengths_near`, that each displacement
  other than 0 is taken at countably many coordinates (for instance rational
  fractions), funnels cannot exist and the adversary may read at generic
  points of a path (`--countable`). The script then covers all 172 families
  of starts: 164 in a minute (1 174 cuts, 7 790 nodes), and the eight landings
  on an entry that flips with a fraction strictly between 0 and 1, which on a
  side whose entries all flip take about 52 000 cuts and 170 000 nodes in
  each of the two cases for the other side (an hour, with `--levels 0
  --split`). With the argument of `no_mirror_threeMoves` this gives
  Theorem 63 of the note: no algorithm whose same-colour fractions lie in
  `[0, 1]` at small distances, with displacements that take each nonzero value
  countably often, solves rendezvous with fixed frames. In particular for
  rational fractions. Its case analysis is found and checked by the script
  (exact arithmetic, a last pass that does not search, and walks of each tree
  at random points with `--test`).

What is in Lean (`FlightFree*.lean`):

- `FlightFreeCheck.lean` defines the trees (`FF.Tree`) and the checker
  `FF.checkTree`. A form is a list of rational coefficients, one for each
  parameter (`FF.Aff`); a region is a list of forms that are positive; every
  comparison comes with a certificate of multipliers. The nodes: `ask` reads
  an entry for the first time and has five children (the entry flips or keeps
  with a new parameter as displacement, flips in place, flips and reaches,
  keeps and reaches); `cut` splits the region by the sign of a form, and
  treats the part `f = 0` by substitution of the newest parameter; `gen`
  takes a generic point of a path, with the values that it may be assumed to
  avoid; `cutA` is a cut whose part `f = 0` is one of these values; `fly` and
  `idle` end in the two outcomes of the game; `contra` closes a branch on two
  facts that contradict each other; `witK` and `witD` introduce the entry
  that exists because a side has no trap (an entry that keeps below a bad
  pair whose two colours reach at half its coordinate), or because the flight
  is not doomed (an entry of its path that does not flip in place).
- `FlightFreeSound.lean` and `FlightFreeTree.lean` prove `FF.tree_sound`: a
  tree that the checker accepts gives the outcome of the game (`FF.GameStep`)
  for every algorithm that satisfies the hypotheses and at every point of the
  region. At a `gen` node the values to avoid exclude countably many points,
  by the hypothesis on the displacements, and an open interval is not
  countable (`FF.Ctx.exists_generic`).
- `FlightFreeCert.lean` is generated: twelve trees (9 132 nodes, 65 215
  certificates, 2.8 MB), each with the statement `checkTree … = true`, proved
  by `decide +kernel` in four minutes in all.
- `FlightFreeMain.lean` proves `flight_free`. Its hypotheses: fractions in
  `[0, 1]`, no entry that keeps and stays, no coordinate where both colours
  stay (`FF.FreeZone`); each nonzero displacement at countably many
  coordinates (`CountDisp`); on the side opposite to the landing coordinate,
  no trap, or only entries that flip; on the side of the landing coordinate
  `t`, no trap, or only entries that flip **and** the entry of the flight at
  `t` flips in place or reaches.
- `no_mirror_free_of_no_trap`, `no_fixedFrame_free_of_no_trap`: with fractions
  in `[0, 1]` and countably repeated displacements up to `ε`, an algorithm
  without a trap up to `ε` does not solve rendezvous. This is
  `no_mirror_of_no_trap` beyond the three moves.

All of this is checked by the kernel, with the three standard axioms.

The last case (`FlightFreeDecode.lean`, `FlightFreeShortAF.lean`,
`FlightFreeShortNT.lean`, `FlightFreeAll.lean`): the flights that land on an
entry that flips with a fraction strictly between 0 and 1, on a side whose
entries all flip. Their trees have 444 000 nodes and 5.3 million certificates.
The kernel cannot check them as the others, for two reasons that were
measured:

- Lean reads a tree written as a term slowly: about a minute and 2 GB for
  each megabyte (80% of the four minutes that `FlightFreeCert.lean` takes),
  and these terms would have 80 MB.
- The kernel needs about 15 ms and 4 MB for each node, nearly all of it for
  the rational arithmetic of the certificates (1.65 ms and 0.4 MB for one
  certificate, about ten certificates for a node). At this rate a tree of
  6 000 nodes takes 20 GB, and the largest of these trees has 205 000 nodes.

So the trees are written as bytes: a program for a machine with a stack, one
instruction for each value, `store` and `load` for the values that occur
several times; ten bytes for a node, 4.3 MB in all. `FF.decode` runs the
program and returns a tree. Nothing is proved about it, because
`FF.tree_sound` applies to whatever tree it returns. The two generated files
state `checkTree … (decode … data) = true` for four trees (the other side
all-flip or without trap; the start below or above the landing coordinate),
and prove it by `native_decide`: the checker is compiled and run, a minute for
each file. Then:

- `flight_free_short`: the case that `flight_free` leaves out.
- `flight_free_all`: Proposition 62 of the note, with the hypothesis that on
  each side there is no trap or only entries that flip.
- `no_mirror_free`, `no_fixedFrame_free`: Theorem 63 of the note. The proof
  takes a trap from `no_mirror_free_of_no_trap`, a radius below which a side
  with a trap has only entries that flip (`TrapSide`), and the flight that
  starts from both robots idle at half the coordinate of a trap, as
  `no_mirror_threeMoves` does.

These four statements depend on `propext`, `Classical.choice`, `Quot.sound`,
`Lean.ofReduceBool` and `Lean.trustCompiler`: they trust Lean's compiler to
evaluate the checker. The checker and its soundness are checked by the
kernel. What would remove the two extra axioms is a check of these trees by
the kernel: smaller trees, or a checker that costs the kernel less (on the
part that was measured, 43% of the certificates prove again a comparison that
a node above already proved).

To regenerate the trees (two minutes, then a little over an hour):

```
python3 proof/flight_free_lean.py --lean lean/RegularLights/FlightFreeCert.lean
python3 proof/flight_free_lean.py --short lean/RegularLights/FlightFreeShort
```

A proof for every fraction in `[0, 1]` is missing.

Two questions are open. `no_mirror_of_no_trap` and `no_mirror_threeMoves` are
for the fractions `0`, `1 / 2` and `1`: rules that read the distance with other fractions are
covered only by the theorems that are not about the three moves, such as
`no_mirror_of_closed`, `no_mirror_of_convex`,
`no_mirror_of_keep_halve_intervals` and `no_mirror_of_stay_halve_side`. And
every result of this section uses mirror-image orientations and a common unit;
the adversary could also give the robots different units.

All theorems of this section depend on the three standard axioms only, except
`flight_free_short`, `flight_free_all`, `no_mirror_free` and
`no_fixedFrame_free`, which depend also on `Lean.ofReduceBool` and
`Lean.trustCompiler` (see "Every fraction at once" above).
