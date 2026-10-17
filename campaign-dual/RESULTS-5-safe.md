# The five-colour safe-light dual campaign

Run of `campaign_dual` over the cyclic phase rule, clauses 1--3, at five colours
with safe lights. This is the under-approximating side: a LIVELOCK refutes, and
silence would prove nothing. The companion run of the over-approximating checker
(`campaign/`, `campaign/RESULTS.md`) certified none of these, which on its own
settles nothing.

## Result

**No survivor.** Every one of the 10,896,201,253,125 colour-permutation classes the rule
admits at five colours carries an explicit fair gather-free execution, so none of
them solves rendezvous.

```
shards                    : 1024, all exit 0
range cover               : [0, 10896201253125) with no gap and no overlap
candidates scanned        : 10,896,201,253,125   (measured, not computed)
NO total                  : 10,896,201,253,125
  exact FSYNC             : 10,874,278,662,336   (99.799%)
  exact SSYNC             : 20,063,974,469   (0.184%)
  ASYNC depth-first       : 1,847,019,630
  ASYNC breadth-first     : 11,444,828
  final pass (flight 0)   : 151,862
SURVIVORS                 : 0
  exhausted / restricted / truncated / capped : 0 / 0 / 0 / 0
wall                      : 662.1 shard-hours (27.6 core-days)
per shard                 : min 0.31 h, median 0.32 h, max 4.32 h
```

All four of `exh`/`rexh`/`trunc`/`cap` are zero, so no candidate was left
undecided by a budget: the zero is a property of the space, not of the search
depth.

## Provenance

Every one of the 1024 state files carries `build=a07ef67b84f2ec70`, which
is the fingerprint of the `campaign_dual.rs` in this directory --- the build
carrying all five control families, including the two differentials on the
synchronous filters. That matters here more than anywhere: exact FSYNC alone
decides 99.8% of this result, and it had no control at
`n >= 5` until those were added.

## Independent check

20 000 rule algorithms sampled across the space, parsed from their code strings
and simulated in Python with exact rationals, entirely outside the Rust:

```
algorithms compared          : 20000
disagreements with the Rust  : 0
```

and the 73 the simulation finds are *not* fully synchronously livelocked are
exactly the 73 the checker routes onward to the semi-synchronous stage.

## What it licenses, and what it does not

> No five-colour class-L algorithm satisfying clauses 1--3 of the cyclic phase
> rule solves rendezvous of two robots in ASYNC with safe lights.

And nothing wider. Those 10,896,201,253,125 classes are some 1.3e15 algorithms, which is
about 5.2e-15 of the five-colour class-L space. It is a theorem about a design
rule, not about five colours. It does subsume the clause-4 level, which the rule
contains.

