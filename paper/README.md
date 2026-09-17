# Research note: synthesising rendezvous algorithms with regular lights

`regular-lights.tex` consolidates the findings on rendezvous of two robots with
*regular* lights, the open question left by

> X. Défago, A. Heriban, S. Tixeuil, K. Wada. *Using model checking to formally
> verify rendezvous algorithms for robots with lights in Euclidean space.*
> Robotics and Autonomous Systems 163 (2023) 104378.

Headline result: **three colours suffice** in ASYNC with regular lights, with the
complete three-colour solution set (seven algorithms up to colour renaming) and a
design rule that generates them.

## Building

```
make          # or: pdflatex regular-lights.tex (twice)
```

## Artefacts referenced by the note

| what | where |
|---|---|
| the three-colour algorithm | `../src/promela/Regular3.pml` |
| a structurally different solution | `../src/promela/Regular3alt.pml` |
| the failed attempts it is compared against | `../src/promela/Regular3a.pml` … `Regular3d.pml` |
| the fast checker and searcher | `../src/bin/fast_check.rs` |

Every number in the note is reproducible with the commands in its appendix.
