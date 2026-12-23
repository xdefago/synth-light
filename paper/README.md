# Research notes on rendezvous with regular lights

Two independent documents.

## `two-colour-impossibility.tex`

**Two colours never suffice** for rendezvous in ASYNC with regular lights, for
*arbitrary* algorithms: any function from what a robot sees in its local frame
to a next colour and a destination. The proof is four explicit adversaries and
is formalised in Lean 4 (`../lean`, `RegularLights.no_two_colour_algorithm`).
Section 6 records which powers of the adversary the proof uses. Only one
adversary reads a robot in flight. Without that convention every algorithm
still fails, at the price of one move that stops short (Theorem 1′,
`RegularLights.no_two_colour_algorithm_noFlight`). That move is needed: with
rigid moves, one rule table solves rendezvous without reading in flight
(`../proof/noflight_check.py`, an exhaustive search).

Viglietta's class `L` (a robot uses its lights only) is a special case, and
such an algorithm does not read its frame. So for class `L` the result holds
unchanged when each robot keeps its unit, its orientation or both
(`RegularLights.no_classL_mirror`). Sections 9 and 10 are about algorithms
outside class `L`, which read the distance or the side.

Section 9 keeps each robot's unit of length fixed, so that algorithms can react
to measured distances. Every algorithm still fails if, at small distances, a robot
that reads its own colour heads for a point between itself and the other robot,
both included, however the fraction of the way and the next colour depend on the
distance (Theorem 32(1), `RegularLights.no_rendezvous_of_convex_near`;
`../proof/convex_check.py` replays its adversary). So a solution would have to move,
at arbitrarily small distances, away from the other robot or past it. It would also have
a distance `d` at which one colour changes and heads for the midpoint, while the other
colour changes at every distance up to `d/2` and, at `d/2`, heads exactly for the other
robot (Theorem 32(2), `RegularLights.no_rendezvous_of_flip_zone_reach` and
`RegularLights.exists_halve_reach_of_unitOne`). And with no
assumption at all on the moves, every algorithm fails in which a robot that reads its
own colour always changes colour (Theorem 32(3),
`RegularLights.no_rendezvous_of_always_flips`), and so does every algorithm whose
entries that change the colour move by a fraction of the way taken from a countable set,
such as the rationals, or by a length taken from a finite set, whatever its other entries
(`RegularLights.no_rendezvous_of_fractions_or_lengths`), and every algorithm in which
each colour, at arbitrarily small distances, keeps itself and moves by a fraction of the
way taken from a countable set (`RegularLights.no_rendezvous_of_keep_fractions`), and
every algorithm in which each colour takes each length of move other than `0` at
countably many distances only and moves at uncountably many distances of every interval,
whatever its fractions (`RegularLights.no_rendezvous_of_countable_lengths_any`), and
every algorithm in which the length of move of each colour is a continuous function of
the distance, constant on no interval (`RegularLights.no_rendezvous_of_continuous_lengths`). More
generally a solution would need a colour that flips in place on an interval of
distances, a precise combination of three moves around it (a *snare*) at uncountably
many distances, with uncountably many lengths, each followed by an endless solo run, entries that keep their colour,
at entries that change the colour, infinitely many lengths of move, each at uncountably
many distances, and, close to `0`, at entries that keep the colour, countably many lengths
of move only, and even at all entries unless they change the colour where uncountably many
of the snares close, and, on some interval of distances, countably many lengths of move only
(`RegularLights.no_rendezvous_of_no_snare`), and every play of a simple game, in which
one robot runs alone next to the other one frozen and they take turns, would have to end
in such a snare (`RegularLights.no_rendezvous_of_swap`,
`RegularLights.no_rendezvous_of_ping_pong`); whether one exists is open. The adversary
need not win once the robots stand at exact distances (Section 9, paragraph "Exact
distances"): on a lattice, with regular lights, reads in flight anywhere on the path and
rigid moves, a search (`../proof/exact_cegis.cpp`, each table checked again by
`../proof/exact_verify.py`) finds two-colour tables that solve rendezvous from the
initial distances 2, 4 and 6, and from 2 and 4 even when every read at a distance that
is not an integer changes nothing; and some still do, with tables up to distance 4 or 6,
when they must have no endless simple run (Lemma 23), as every algorithm of the open case.
So a proof has to act before the robots reach such distances, or through the reads in
flight at generic distances (escapes, counted as wins for the adversary). If both
colours lose there no table survives; if only `W` does, none survives without endless
simple runs; and none survives a model of the open case, `B` flipping in place on `(0, 2)`,
`(2, 4)` or `(1, 2)` with escapes of `W` there (tables up to distance 6, initial distances
2, 4 and 6; the searches for other intervals and a box of 8 were stopped unfinished on
2026-12-18). These boxes are small, so this is
evidence, not a proof. Nor does a
search find a solution among the tables that repeat at every scale, with infinitely many
bands of distances (Section 9, paragraph "Infinitely many bands";
`../proof/octave_cegis.cpp`, checked again by `../proof/octave_verify.py` and
`../proof/octave_endless_verify.py`): with a period of 1 octave, or of 2 octaves and one
breakpoint per octave, no table breaks the three cases of Theorem 32; with a period of 3
octaves and one breakpoint, all 210,312 tables proposed fail, most by a cycle and most of
the others by the proof of Theorem 32(3) with the field of rationals
(`RegularLights.no_rendezvous_of_rational`). The case of the moves `Stay`/`ToHalf`/`ToOther`
(`RegularLights.no_rendezvous_threeMoves`) came first. The other theorems say more about moves outside `[0, 1]`, or about
algorithms restricted at few distances only. Every algorithm
whose same-colour moves are fractions of the way towards the other robot fails,
if these fractions lie in `[0, 1]` at small distances
(`RegularLights.no_rendezvous_of_countable_lengths_near`) or in `[0, 2)` at
every distance, overshooting the other robot by less than the distance
(`RegularLights.no_rendezvous_of_countable_lengths_lt_two`), as long as each
length of move is used at countably many distances only; countably many
fractions are a special case. This is Theorem 27. Theorem 28 covers steps of
fixed length: every algorithm whose same-colour moves are, at each distance, a
fraction other than `1` or a length, from a countable field such as the
rationals, fails, whatever the range of the fractions
(`RegularLights.no_rendezvous_of_field_lengths`,
`RegularLights.no_rendezvous_of_rational_lengths`); its adversary starts at a
distance outside the field, so that no move ever closes a gap exactly.
Theorem 29 allows `ToOther` too (`RegularLights.no_rendezvous_of_field_reach`),
unless some colour, on flipping, both stays at one distance and heads for the
other robot at another; the adversary lets a robot land and cross the other
instead of reading it in flight when that read could close the gap. Theorem 30
(`RegularLights.no_rendezvous_of_field_stepoff`) allows such a colour too,
provided that, wherever it heads for the other robot, the other colour steps
off by a fraction of the field (in `(0, 2)` if it flips, the first colour's
fractions then lying in `[0, 2]`; it is never `0` or `1`, since otherwise each
colour would stay or reach at that distance): the robot standing on the point
where the first one will land leaves it at an offset outside the field and does
not come back to it modulo the field. More generally
(`RegularLights.no_rendezvous_of_field_walk`, case 3), that robot may first flip
in place or move by lengths of the field while the first one is kept frozen, as
long as this walk ends with a fraction of the field at one of three kinds of
entries, or with an escape: the frozen robot takes off, and the walker reads it
in flight at a distance outside the field where it keeps by a fraction of the
field, and takes off before it lands
(`RegularLights.no_rendezvous_of_field_escape` when this is open at once, at a
smaller distance than the step-off); what is left is a walk in which it flips
with the frozen robot's new colour and heads for it with no escape open, or one
that never ends. Case 4 (`RegularLights.no_rendezvous_of_field_walk_null`)
allows both on a null set of distances, with the escapes at points of
`K + K x`: the adversary keeps the robots in a countable vector space over the
field that meets the null set only inside the field, spanned by points chosen
one by one outside null sets. On quantized tables walks that never end occur,
but only on null sets, whereas the first of these exits fills a set of
positive measure; an adversary that chooses its reads in flight with a
look-ahead avoids it on every table tried (`../proof/walk_steer.py`). Theorem 31
(`RegularLights.no_rendezvous_of_lattice_three`) uses the opposite adversary,
which measures only the distances `d / 2^n`: an algorithm fails if, at those
distances, a robot that reads its own colour stays, heads for the midpoint or
heads for the other robot, with any next colour and whatever it does elsewhere,
unless from some `n` on both colours flip, one halves and the other heads for
the other robot, in turn. The rounds have no bounded length: a robot walks down
to the other one, frozen in its write window, and the proof splits on whether
such walks end (`../proof/lattice_all.py` replays them). Since quantized steps
of fixed length (`2^⌊log₂ x⌋` or half of it) reach or halve exactly at the
powers of 2, every table of such steps fails, with any number of distance bands
(`RegularLights.no_rendezvous_of_quantized_octaves`). The
general case with fixed units is open. Besides snares, keeps, and moves outside `[0, 1]`
at arbitrarily small distances, a solution would need a length of move used at uncountably many
distances or a fraction outside `[0, 2)`; and, if its moves come from a
countable field, a colour that, on flipping, stays at uncountably many
distances and heads exactly for the other robot at uncountably many others,
where the walk of the other colour does not always end well, and, if it does
not escape, fails on a set of distances of positive measure. A search that came before
Theorems 31 and 32(1) (`../proof/quantized_search.py`) refutes every table of
quantized steps with up to four bands without them, and
`../proof/lattice_periodic.py` refutes, by computation, every
pattern of period at most ten in which a colour both stays and reaches.

Section 10 also fixes each robot's orientation, which lets a robot read on
which side it sees its partner. That bit alone does not help: every algorithm
whose same-colour rule reads the colour and the side but not the distance
fails, whatever its moves (`RegularLights.no_mirror_of_side_only`), and so
does every algorithm when each robot keeps its orientation and the adversary
chooses the unit (`RegularLights.no_oriented`). When the rule reads the side
and the distance together, a three-move solution is pinned down to one shape
(`RegularLights.no_mirror_of_no_trap`):
at arbitrarily small distances it must have a *trap*, a coordinate `y` at which
one colour flips in place while the other flips and heads for the midpoint,
with both colours flipping and reaching at `y/2` and always flipping below
`y/2`. So an algorithm that never stays fails, and so does one whose moves do
not read the distance, whatever its colours do. Traps do not help either:
every three-move algorithm fails with fixed frames
(`RegularLights.no_fixedFrame_threeMoves`). The case analysis behind this
theorem has two real parameters. A script, `../proof/flight_cert.py`, writes
it as 106 proof trees, and Lean's kernel checks them with a checker that is
proved sound (`RegularLights.FG.cover_sound`). One more step is in Lean in
part (Section 10.8, Theorem 63): with the displacement of each entry as a real
parameter, `../proof/flight_free.py` plays the same game for every fraction in
`[0, 1]` at once, and it wins when each nonzero displacement is used at
countably many coordinates, for instance with rational fractions. Lean checks
its proof trees too, with a second checker that is proved sound
(`RegularLights.FF.tree_sound`), and proves the theorem
(`RegularLights.no_fixedFrame_free`). In one case the trees are too large for
Lean's kernel: a flight that lands on an entry that flips with a fraction
strictly between 0 and 1, on a side whose entries all flip. There the checker
is run as compiled code (`native_decide`), so this theorem, alone in the
note, depends on the axioms `Lean.ofReduceBool` and `Lean.trustCompiler`.
Without that case the kernel proves that such a solution needs a trap
(`RegularLights.no_fixedFrame_free_of_no_trap`, Corollary 64).
Without the hypothesis on the displacements
the statement the proof rests on is false (Remark 61, a "funnel"). Another
adversary, that of Theorem 28 for fixed units, carries over unchanged (Section
10.9, Theorem 65): an algorithm whose fractions other than 1, or whose
displacements, lie in a countable field such as `ℚ` fails with fixed frames,
whatever their range, so steps of fixed length fail too
(`RegularLights.no_fixedFrame_of_field_lengths`, standard axioms only). With
`ToOther` added, the adversary of Theorems 29 and 30 carries over too (Section
10.10, Theorem 66, `RegularLights.no_fixedFrame_of_field_stepoff`), with new
steps for the entries that keep and head for the other robot, and two more
hypotheses where the robot that steps off flips: it does not head for the
frozen robot, and, if it moves, the colour that flips both ways has no such
entry at a coordinate outside the field
(`proof/oreach_check.py` runs this adversary). For other moves, with rules that read both the side and the distance, the question
is open. Earlier searches
agree: a search refutes every table that reads the side and one, two or three
distance bands, and with up to five bands every table falls under a Lean
theorem or has a closed set of macro-steps that a script finds
(`RegularLights.no_mirror_of_closed` proves the criterion and every step, not
each closed set).

Section 11 leaves two colours, for class `L`. With *safe* lights no finite
number of colours suffices (`RegularLights.Safe.no_classL_safe`), whatever the
moves. With regular lights, a robot that keeps reading its own colour must go
through at least three colours before it comes back
(`RegularLights.Safe.no_classL_regular_of_two_cycle`); at three colours the
colours form one cycle.

The first version of the note covered only the 1,679,616 rule-table algorithms,
with a *certificate* (`../proof/certificate.json`): an explicit fair gather-free
execution for each of the 1296 apart-rule-sets. It remains as an independent
check of that case:

```
python3 ../proof/check_certificate.py     # prints ALL CHECKS PASSED
cd ../lean && lake build                  # checks the Lean development
```

## `regular-lights.tex`

Consolidates the findings on rendezvous of two robots with
*regular* lights, the open question left by

> X. Défago, A. Heriban, S. Tixeuil, K. Wada. *Using model checking to formally
> verify rendezvous algorithms for robots with lights in Euclidean space.*
> Robotics and Autonomous Systems 163 (2023) 104378.

Headline result: **three colours suffice** in ASYNC with regular lights, with the
complete three-colour solution set (seven algorithms up to colour renaming) and a
design rule that generates them. For safe lights it reports exhaustive
refutations at two and three colours and, inside the design rule, at four and
five; the other note now proves the general statement for class `L`. Its status table
also records the finished three-colour distance-aware sweep with regular lights (LIP6
cluster, `../cluster/README.md`): 1,893,169,989 algorithms certified for rigid motion,
206,128,327,932 refuted and 23,304,672 undecided, so a three-way classification, not a
complete one.

## Building

```
make                                   # both notes
make two-colour-impossibility.pdf      # just one
```

## Artefacts referenced by the note

| what | where |
|---|---|
| the three-colour algorithm | `../src/promela/Regular3.pml` |
| a structurally different solution | `../src/promela/Regular3alt.pml` |
| the failed attempts it is compared against | `../src/promela/Regular3a.pml` … `Regular3d.pml` |
| the fast checker and searcher | `../src/bin/fast_check.rs` |
| the impossibility certificate | `../proof/certificate.json` |
| its standalone validator | `../proof/check_certificate.py` |
| the searches that produced it | `../proof/full_sweep.py`, `witness.py`, `make_certificate.py` |
| the controls | `../proof/sweep_control.py`, `l3_controls.py`, `start_sweep.py` |

Every number in the note is reproducible with the commands in its appendix.
