export const meta = {
  name: 'settle-campaign',
  description: 'Prepare one server campaign that settles every open item, including the non-rigid acceptance condition',
  phases: [
    { title: 'Design', detail: 'two independent attacks on the non-rigid problem' },
    { title: 'Specify', detail: 'one design, or an honest statement that it does not work' },
    { title: 'Build', detail: 'the unified standalone campaign' },
    { title: 'Validate', detail: 'selftests and ground truths, inside a hard budget' },
    { title: 'Ship', detail: 'README, run.sh, job list, and what it cannot settle' },
  ],
}

const BRIEF = `
# COMPUTE BUDGET — this is the third time it has had to be said

This laptop is NOT the compute target. The owner has asked three times that the
main computation happen on a dedicated server, and a previous workflow
nonetheless drove the machine to load average 45 and had to be killed. The
ENTIRE workflow now has about five minutes of local CPU, shared across every
agent.

Hard rules, per agent:
  * --threads 1 on everything;
  * no search over a space larger than ~10^5 candidates;
  * nothing above three colours, ever, and no distance-aware sweep;
  * individual \`verify\` calls, replays and samples of a few thousand are what
    you should rely on: they cost milliseconds;
  * a selftest may be run once;
  * ANY cost figure you report must come from a small measured sample plus
    arithmetic, or from the program's own probe mode specified for the server --
    never from running the thing.

If a check needs more, SPECIFY it as a server job. An agent that saturates this
machine has failed regardless of what it found.

# Where the project stands

Repository /Users/tixeuil/src/spin/synth-light. Two checkers, sound in opposite
directions:

    src/bin/fast_check.rs    over-approximates.  PASS => the algorithm works.
    src/bin/lasso_check.rs   under-approximates. LIVELOCK => it does not.

Read paper/regular-lights.tex (especially \\label{sec:defect}),
campaign-dual/README.md, campaign-recheck/README.md and proof/DUAL_CHECKER.md.

Settled, and NOT in scope — these rest on exhibited executions, which no defect
in an abstraction can invalidate:
  * two colours: every algorithm refuted with regular and with safe lights;
  * three colours class L: the seven, and all others refuted;
  * three colours distance-aware, SAFE: the whole 9^18 space refuted, via
    apart-independence;
  * four and five colours, cyclic phase rule, safe: refuted (campaign-dual).

Open, and what this campaign must settle:

  (A) THE NON-RIGID ACCEPTANCE CONDITION. fast_check.rs was repaired after it
      was found unsound, but the repair models RIGID motion and deletes FAR from
      the asynchronous state space. The published model is NON-rigid. Its own
      documentation (src/bin/fast_check.rs, section "Rigidity") explains why a
      naive non-rigid simulation certifies nothing: the lethal cycle is both
      robots FAR, each ToOther, each landing short and still FAR. Under a fixed
      delta > 0 that cannot repeat for ever, since the gap drops by at least
      delta each time -- but that is a well-founded measure a finite state space
      does not carry. The old end_move(FAR,.) = NEAR hard-coded that progress
      argument as a single transition, which is not a simulation step.
      The conjecture to test: keep FAR, ALLOW a short landing FAR -> FAR as a
      transition, and forbid it inside an ACCEPTING cycle -- because infinitely
      many such steps are impossible at a fixed delta. If that is sound it
      restores non-rigid certification without the hard-coding. Decide whether
      it is sound, and if not, say what is.

  (B) THE RE-CENSUS. campaign-recheck/ already defines nine jobs re-running
      every published count under the corrected relation, each running BOTH
      relations over the same space so the published figure is re-derived in the
      same pass. 39,182 (four colours) is known to be a lower bound; 299,538
      (five-colour regular sample) is equally exposed.

  (C) THE UNDECIDED ENUMERATION, open question 4: every three-colour
      DISTANCE-AWARE regular-light algorithm that neither checker decides.
      campaign-cover/ implements this but is BLOCKED: its YES side calls the
      old, broken fast_check. The mechanism it uses is sound and worth keeping:
      9^18 collapses because a refutation reads only one to three of the nine
      co-located rules, so each covers 9^6 to 9^8 fillings; the residue needing
      a co-located Look is 537 apart parts, which campaign-cover re-derives.

  (D) OPTIONAL, and say so if you judge it out of scope: src/promela/Robots.pml
      line 33 carries defect 1 verbatim (obs.same_position = position == SAME),
      so the SPIN cross-validation the paper relies on was against a model with
      the same bug. A patch plus a validation plan is worth having; running SPIN
      is a server job.

# What you are building

ONE standalone campaign, campaign-settle/, in the style of campaign-dual/: a
single self-contained Rust file built with plain \`rustc -O\` (no cargo, no
crates.io, no network -- the server may have none), with sharding,
checkpoint/resume, a selftest that run.sh gates on, and output that distinguishes
a budget that ran out from a space that was exhausted.

It must carry every transition relation it needs -- the shipped one, the
corrected rigid one, and the non-rigid one if (A) succeeds -- and run them over
the same space in one pass, so every published figure is re-derived at the
moment the new one is computed. A provenance mismatch must void the run.

# House rules

Only results that exhibit something are theorems: a PASS exhibits a proof, a
LIVELOCK exhibits an execution, and both silences are empty. Never write that an
UNDECIDED algorithm works. Report measured numbers, never expected ones -- this
project has twice been given a projection wrong by more than 20x because a rate
measured on an easy population was used to price a hard one.
`

const ANGLES = [
  ['ranking-sound', `# Your angle: is the ranking conjecture sound?

Decide whether "forbid a short-landing FAR -> FAR step inside an accepting
cycle" is a correct acceptance condition for non-rigid motion, or whether it is
wrong, or whether it is sound but incomplete.

Work it properly: state the well-founded measure, state what an accepting cycle
of the abstraction is supposed to witness in the exact model, and show whether
excluding those edges excludes exactly the spurious cycles or also some real
ones. Watch for the case the conjecture most likely gets wrong -- a real
non-rigid livelock in which the gap does NOT shrink without bound, for instance
because the robots separate again between short landings.

Check it against what is already known: proof/ contains two-colour non-rigid
livelocks (Theorem 2 of paper/two-colour-impossibility.tex, blind_counterexample.py)
that a correct non-rigid checker must still refuse to certify. If your condition
would certify an algorithm those executions refute, it is wrong, and that is the
cheapest possible test.`],

  ['ranking-alternatives', `# Your angle: what else could restore non-rigid certification?

Assume the ranking conjecture fails or is incomplete, and find what else works.
Options worth weighing, and you may find better:
  * a bounded-delta abstraction: FAR split into finitely many gap classes, with
    the progress argument discharged by the finiteness of the chain;
  * carrying the ranking as a lexicographic acceptance condition rather than an
    edge exclusion;
  * proving once, outside the checker, that a fixed-delta non-rigid execution
    whose abstraction has a FAR-cycle must also have a rigid counterpart, which
    would let a rigid PASS imply a non-rigid one;
  * accepting rigid-only certification and characterising exactly what is lost.

For each, say what it would cost to implement and to validate, and what it would
license. Be concrete enough that the next agent can build the winner.

The last option is a legitimate answer. A campaign that settles the rigid
question honestly is worth more than one that claims the non-rigid question on a
condition nobody checked.`],
]

phase('Design')
const designs = await parallel(ANGLES.map(([k, p]) => () =>
  agent(`${BRIEF}\n\n${p}`, { label: `design:${k}`, phase: 'Design', effort: 'max' })
    .then(r => ({ angle: k, r }))))

const ok = designs.filter(d => d && d.r)
log(`${ok.length}/2 designs returned`)

phase('Specify')
const spec = await agent(
  `${BRIEF}\n\n# Two designs\n\n` + ok.map(d => `## ${d.angle}\n${d.r}`).join('\n\n') +
  `\n\n# Your task\n\nDecide what the campaign will do about non-rigidity, and ` +
  `say so in one unambiguous paragraph: either a specified acceptance condition ` +
  `with its soundness argument, or a statement that non-rigid certification is ` +
  `not available and what the campaign will certify instead.\n\n` +
  `Where the two designs disagree, decide by testing against the known ` +
  `non-rigid livelocks in proof/, not by preference. If the ranking condition ` +
  `would certify an algorithm those refute, it is dead and you should say so ` +
  `plainly rather than patching it.\n\n` +
  `Then list every job the campaign must run, with the space, the published ` +
  `figure it re-derives, and what each would settle. Keep compute to replays ` +
  `and individual verify calls.`,
  { label: 'specify', phase: 'Specify', effort: 'max' },
)

phase('Build')
const built = await agent(
  `${BRIEF}\n\n# The specification\n\n${spec}\n\n# Your task\n\n` +
  `Build campaign-settle/: campaign_settle.rs, README.md, run.sh, .gitignore.\n\n` +
  `HOW to build it, and this is not optional: a previous attempt at this stage ` +
  `STALLED and was killed because it tried to emit a 150,000-character Rust ` +
  `file in one Write. Do NOT author campaign_settle.rs from scratch. Instead: ` +
  `cp campaign-recheck/campaign_recheck.rs campaign-settle/campaign_settle.rs ` +
  `(it already carries both relations and the dual-pass provenance design), ` +
  `then modify it INCREMENTALLY with Edit calls, one concern at a time, ` +
  `rebuilding after each so a mistake surfaces immediately. Lift the covering ` +
  `sweep and the 537-residue derivation from campaign-cover/campaign_cover.rs ` +
  `and the sharding, resume and selftest shape from campaign-dual/campaign_dual.rs ` +
  `the same way -- by copying the specific functions you need, not by retyping ` +
  `them. Say in the README what came from where.\n\n` +
  `The jobs it must offer are those the specification lists -- the re-census, ` +
  `the undecided enumeration, and whatever non-rigidity turned out to allow. ` +
  `Every job must re-derive its published figure in the same pass as the new ` +
  `one, and void the run on a mismatch. A \`probe\` mode must measure per-job ` +
  `cost ON THE SERVER; do not measure it here beyond a few thousand candidates.\n\n` +
  `Build it and run its selftest once. Nothing else.`,
  { label: 'build', phase: 'Build', effort: 'max' },
)

phase('Validate')
const val = await agent(
  `${BRIEF}\n\n# The program\n\n${built}\n\n# Your task\n\n` +
  `Re-verify what can be checked in seconds: that it builds with plain rustc, ` +
  `that its selftest passes and has genuine positive controls rather than only ` +
  `zeros, that the six and the nine unsoundness witnesses in campaign-cover/ ` +
  `come out refuted by the corrected relation and certified by the shipped one, ` +
  `that the seven three-colour solutions and Reg4 and Reg6 are still certified, ` +
  `and that a mutant which always answers one way fails the selftest.\n\n` +
  `Then audit the honesty of its reporting: does it distinguish exhausted from ` +
  `truncated, does it ever imply an UNDECIDED algorithm works, and does the ` +
  `provenance check actually void a run when the relations disagree about a ` +
  `published figure? Test that last one by feeding it a deliberately wrong ` +
  `expectation.\n\n` +
  `Stay within a minute of CPU. Specify anything larger as a server job.`,
  { label: 'validate', phase: 'Validate', effort: 'max' },
)

phase('Ship')
const ship = await agent(
  `${BRIEF}\n\n# The program\n\n${built}\n\n# The validation\n\n${val}\n\n` +
  `# Your task\n\nFix what validation found, then finish campaign-settle/ for ` +
  `shipping.\n\n` +
  `The README must open with a table of every job: name, space, published ` +
  `figure, what a result would settle, and the measured cost -- or, where cost ` +
  `was not measurable here, the exact probe command to run first on the server ` +
  `and what it will tell you. No invented numbers.\n\n` +
  `It must then say, in its own section and without hedging, WHAT THIS CAMPAIGN ` +
  `CANNOT SETTLE. At minimum: whether non-rigid certification is included or ` +
  `not and why; that an UNDECIDED set is not a set of algorithms that work; that ` +
  `the whole YES side rests on a simulation obligation tested by sampling and ` +
  `not proved; and that src/promela/Robots.pml still carries the original defect ` +
  `unless the campaign repairs it.\n\n` +
  `Finally, a one-page ORDER OF OPERATIONS: which job to run first, which ` +
  `results make later jobs unnecessary, and where a surprising answer should ` +
  `stop the run and come back for a decision.\n\n` +
  `Run nothing beyond the selftest. Report what you wrote and what is unresolved.`,
  { label: 'ship', phase: 'Ship', effort: 'max' },
)

return { spec, built, val, ship }
