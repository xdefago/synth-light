# Towards a two-colour impossibility proof for regular lights

**Status: incomplete.** A reduction from 1,679,616 algorithms to 26 rule-sets,
with the hard cases discharged. The last 26 are open.

## The claim

> **Conjecture.** No two-colour algorithm — even one that can see whether the
> robots are co-located — solves rendezvous of two robots in ASYNC with regular
> lights, non-rigid motion and arbitrary initial colours.

The exhaustive search (`fast_check full 2 --light regular search --all`)
certifies none of the 1,679,616 such algorithms. That is *not* a proof: the
verification model is a conservative abstraction, so each of its counter-examples
may be spurious. What follows is an attempt to replace it with adversary
strategies that are realisable in the Euclidean plane.

## Setting

Two robots on a line (all three moves target points on the segment between them,
so the configuration never leaves it). Non-rigid motion with parameter `delta`: a
robot commanded to `t` from `p` ends anywhere at distance `>= min(delta, |t-p|)`
along the way, the adversary choosing; in particular it is *forced to arrive*
when `|t-p| <= delta`. An algorithm is a map

    (my colour, other's colour, co-located?) -> (new colour, move)

with colours in `{0,1}` and moves in `{Stay, ToHalf, ToOther}`. Regular lights:
a Look taken while the other robot is writing its light returns either the old or
the new colour, the adversary choosing, independently per Look.

Two facts used throughout:

* **Gathering is absorbing and only ToOther achieves it.** From a common point
  every move target is that same point, so the robots can never separate once
  both are there with no pending move. Conversely a lone moving robot lands on
  the other only via ToOther: ToHalf targets the midpoint, which differs from the
  other's position whenever they are apart.
* **ToHalf alone never gathers.** Sequentially halving a positive distance keeps
  it positive for ever.

## The lemmas

Each is a family of schedules, described so that its realisability can be checked
by hand. `D[c][x]` is the rule applied by a robot of colour `c` seeing colour `x`
while apart; the co-located rules are never reached by any of these strategies,
so they are unconstrained.

| | strategy | defeats |
|---|---|---|
| **L1** | **Symmetric synchronous.** Both robots at colour `c`, distance `<= delta`, activated in lockstep. They stay symmetric: Stay moves nothing, ToOther makes them swap (each destination is within `delta`, so each is reached), and only ToHalf gathers them. Adversary wins iff the orbit of `c` under `g(c) = D[c][c]`'s colour never meets a ToHalf. | 864 / 1296 |
| **L2** | **Centralised, no ToOther.** Robots alternate complete atomic cycles, so every Look is truthful. Wins iff the colour dynamics has a cycle that activates both robots and never calls ToOther. | 960 / 1296 |
| **L3** | **Total blindness** *(regular lights)*. With two colours a light being written from `c` to `1-c` may be read either way — it carries **no information at all**. So the adversary can put every Look of each robot inside the other's write window, provided each write flips the colour, and then chooses both observations freely. Wins if it can always pick a flipping observation that is not a ToOther. | 400 / 1296 |
| **L4** | **Permanent disagreement.** If both off-diagonal rules retain the colour, start the robots at opposite colours: all Looks are truthful, colours never change, and each robot repeats one fixed move. If both move, schedule each robot's Move after the other has moved, so every ToOther aims where the target no longer is. | 40 / 1296 |

Together: **1296 - 34 = 1262 of the 1296 rule-sets**, i.e. 1,635,552 of the
1,679,616 algorithms.

## What survives, and why it is the interesting part

The 34 survivors have one shape, and its mirror under renaming the colours:

    (h,h) -> ToHalf,  flip to o          "agreement on h attempts the meeting"
    (o,o) -> ToOther, flip to h          "agreement on o swaps the robots"

with the two off-diagonal rules free. That is the Viglietta shape, and it is
exactly what one would design by hand.

The load-bearing observation is this. Of the 1,679,616 algorithms, **162** (324
with both colour namings) are certified under ASYNC with *atomic* lights — those
are the genuinely hard cases, the ones no argument that ignores regular lights can
possibly defeat. They use just **two** distinct rule-sets, and **both are
defeated by L3**. So the specifically regular-light part of the conjecture is
done: two-colour blindness is what kills them.

The 34 that remain are all rejected by the model under atomic lights already, so
what they need is an ordinary ASYNC argument, not a regular-light one.

## What remains

`blind_search.py` searches the adversary's choices inside the L3 schedule
(which observation to show at each colour, where to stop each non-rigid move) and
settles a further 8, leaving **26**. They need either a further strategy or a
closer look — and the second possibility is real: a rule-set that survives here
and whose model counter-examples are all spurious would be a two-colour algorithm
for regular lights, and would refute the conjecture rather than confirm it.

One caution recorded because it cost an hour: the plausible argument "in the
blindness schedule every Move is stale, so no ToOther can land" is **false**. Two
robots computing the same midpoint from the same snapshot both move onto it. Any
strategy of this kind has to pin down the geometry, not just the staleness.

## Files

* `two_colour_lemmas.py` — the four lemmas and the coverage count.
* `blind_schedule.py` — the total-blindness schedule simulated in the continuous
  model, with the residue extraction.
* `blind_search.py` — the adversary search inside that schedule.

```bash
python3 two_colour_lemmas.py      # coverage of L1-L3, and the residue
python3 -c "import two_colour_lemmas as t; t.main2()"   # with L4
python3 blind_search.py           # the further 8
```
