# Research notes on rendezvous with regular lights

Two independent documents.

## `two-colour-impossibility.tex`

**Two colours never suffice** for rendezvous in ASYNC with regular lights, for
*arbitrary* algorithms: any function from what a robot sees in its local frame
to a next colour and a destination. The proof is four explicit adversaries and
is formalised in Lean 4 (`../lean`, `RegularLights.no_two_colour_algorithm`).

Viglietta's class `L` (a robot uses its lights only) is a special case, and
such an algorithm does not read its frame. So for class `L` the result holds
unchanged when each robot keeps its unit, its orientation or both
(`RegularLights.no_classL_mirror`). Sections 9 and 10 are about algorithms
outside class `L`, which read the distance or the side.

Section 9 keeps each robot's unit of length fixed, so that algorithms can react
to measured distances. Every algorithm whose same-colour moves are
`Stay`/`ToHalf`/`ToOther` still fails, however its rule depends on the distance
(`RegularLights.no_rendezvous_threeMoves`). For arbitrary moves with fixed
units there are partial results, and the general case is open.

Section 10 also fixes each robot's orientation, which lets a robot read on
which side it sees its partner. That bit does not help: every algorithm whose
same-colour moves are `Stay`/`ToHalf`/`ToOther`, chosen by colour and side,
fails (`RegularLights.no_mirror_of_side_only_threeMoves`), and so do these
three moves when each robot keeps its orientation and the adversary chooses the
unit (`RegularLights.no_oriented_threeMoves`). When the rule reads the side
and the distance together the question is open even for these three moves, but
a solution is pinned down to one shape (`RegularLights.no_mirror_of_no_trap`):
at arbitrarily small distances it must have a *trap*, a coordinate `y` at which
one colour flips in place while the other flips and heads for the midpoint,
with both colours flipping and reaching at `y/2` and always flipping below
`y/2`. So an algorithm that never stays fails, and so does one whose moves do
not read the distance, whatever its colours do. A search refutes every table
that reads the side and one, two or three distance bands. Of the 1,679,616
tables with two bands, the Lean theorems cover all but 256; with three bands
they cover every table without a trap, and the explorer refutes the others.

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
design rule that generates them.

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
