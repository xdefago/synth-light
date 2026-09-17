# Research notes on rendezvous with regular lights

Two independent documents.

## `two-colour-impossibility.tex`

**Two colours never suffice** for rendezvous in ASYNC with regular lights — all
1,679,616 two-colour algorithms are refuted. The proof is a *certificate*
(`../proof/certificate.json`): an explicit fair gather-free execution for each of
the 1296 apart-rule-sets, validated from first principles by
`../proof/check_certificate.py`.

The note is written to be **formalised in Lean**: the model is a transition
system over exact rationals, the argument reduces to three short lemmas plus a
decidable replay, and §7 is a road map. Validate the proof with

```
python3 ../proof/check_certificate.py     # prints ALL CHECKS PASSED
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
