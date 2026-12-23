# Running the current campaign at LIP6

The launcher uses the CPU cluster's **OAR batch scheduler**, via `ssh hpc`.
It follows [the supplied LIP6 setup guide](https://github.com/Allaa-boutaleb/lip6-cluster-setup):
one compute node, an explicit `/nodes=1/core=N` allocation, and `host like 'big%'`.
Batch execution survives disconnecting the laptop. CPU searches need no GPU.

This launches the currently implemented `campaign-settle` workflow: validation,
the two-to-four-colour census, and the three-colour distance-aware cover
enumeration. It supersedes the older `campaign/` and `scripts/classify.sh`
drivers, whose certifying checker has known defects. Read
[`campaign-settle/README.md`](../campaign-settle/README.md) for the mathematical
scope and the meaning of each column.

## Prerequisites

`ssh hpc` must work. Passwordless access is required for unattended operation;
password-based access works when you run the launcher with `--interactive` in
your own terminal. The SSH aliases `hpc` and `lip6` are already configured for
`tixeuil` on this laptop. Passwords should be entered in your terminal, never
in chat.

The compute nodes need Bash and Python **3.8+**. The offline binary package
below needs no Rust installation or network access on the cluster.

For a source-only deployment, the compute nodes also need a recent Rust toolchain
(tested locally with the installed compiler), and Cargo access to its
dependency cache or crates.io. The wrapper adds `$HOME/.cargo/bin` to `PATH`
and loads `python/anaconda3` if Python is missing. SPIN is not required for
the implemented census or cover workers. Installing tools is separate from
submission; a missing dependency fails validation.

If validation reports `No such file or directory: 'rustc'`, install the
[official Rust toolchain](https://rust-lang.org/tools/install/) in your cluster
account. Run this inside your `ssh hpc` session:

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
. "$HOME/.cargo/env"
rustc --version
cargo --version
```

If `curl` is unavailable, use Python to download the
[installer executable directly](https://rust-lang.github.io/rustup/installation/other.html):

```sh
python3 -c 'import os, platform, urllib.request; arch={"x86_64":"x86_64", "aarch64":"aarch64"}[platform.machine()]; path=os.path.expanduser("~/lip6-rustup-init"); urllib.request.urlretrieve("https://static.rust-lang.org/rustup/dist/"+arch+"-unknown-linux-gnu/rustup-init", path); os.chmod(path, 0o700)'
"$HOME/lip6-rustup-init" -y --profile minimal
"$HOME/.cargo/bin/rustc" --version
"$HOME/.cargo/bin/cargo" --version
```

These version commands also work in a C shell, without sourcing Bash's
`.cargo/env` file. The installer downloads the toolchain itself.

The deployed worker already puts `$HOME/.cargo/bin` on its PATH. No source
upload is needed for this dependency fix. Resubmit the failed validation with
`oarsub --resubmit <failed-validation-job-id>` and use the **new** job ID as the
dependency for later submissions. The previous failed job is not a passed gate.

## Offline Linux executables

For the LIP6 `x86_64` nodes, build the executables on the laptop in Docker:

```sh
python3 scripts/build_lip6_linux.py
```

This uses the official Rust 1.95 Alpine image, builds for
`x86_64-unknown-linux-musl` with the baseline x86-64 CPU, and checks that the
ELF files have no dynamic loader or shared-library requirements. The bundle
contains `campaign_settle`, `lasso_check`, and its standalone test executable.
Build dependencies are downloaded by Docker on the laptop. The cluster does
not need to download anything.

Once built, upload the source snapshot **with** those executables:

```sh
python3 scripts/lip6_campaign.py deploy --interactive --prebuilt cluster/runs/linux-x86_64
```

Run the `Submit:` command printed by deployment. Use its new directory and
validation job; the earlier source-only validation job 1410740 failed because
Rust was unavailable. Do not resubmit that old source-only deployment to run
the offline bundle.

For a transferable archive without connecting to the server:

```sh
python3 scripts/lip6_campaign.py package --prebuilt cluster/runs/linux-x86_64 \
    --output cluster/runs/synth-light-linux-x86_64.tar.gz
```

The package binds every executable to its compiled source and includes SHA-256
digests for the archive's files. Validation checks these digests, runs the same
checker gates and fixtures, reproduces the control counts, executes the bundled
lasso tests, and checks disjointness. It invokes neither `rustc` nor `cargo`.
The `PREBUILT=1` setting also prevents the shell driver from attempting a rebuild
when transferred file timestamps differ.

## Deploy and submit

If passwordless SSH is unavailable, run these commands in your own terminal
from this repository:

```sh
ssh hpc
```

Enter your LIP6 secure password when prompted (the gateway and cluster may
each prompt). Once connected, type `exit` to return to the laptop. Then:

```sh
python3 scripts/lip6_campaign.py deploy --interactive
```

Copy the exact `lip6-runs/synth-light-...` directory printed by that command:

```sh
python3 scripts/lip6_campaign.py submit all --interactive --run-dir lip6-runs/synth-light-<id>
python3 scripts/lip6_campaign.py status --interactive --run-dir lip6-runs/synth-light-<id>
```

`--interactive` enables authentication prompts at both SSH hops. Passwords go
directly to SSH through the terminal; the launcher does not read or store them.
It uploads the source snapshot and queues validation, census, and cover as OAR
batch jobs. Once OAR has returned their job IDs, closing the laptop does not
stop the jobs. Supply `--interactive` when resubmitting a worker too.

For unattended SSH access, omit `--interactive` in the commands below.

From this repository on the laptop:

```sh
python3 scripts/lip6_campaign.py deploy
```

This uploads a new source-only snapshot under `~/lip6-runs/`. It includes
untracked experiment sources and required fixture data from the working tree;
it excludes compiled binaries, `.git`, credentials, and previous run output.
Every included file has a SHA-256 digest in `source-snapshot.json`.
The command prints the remote directory and writes a local deployment record
under `cluster/runs/`. Use that directory below:

```sh
python3 scripts/lip6_campaign.py submit validation --run-dir lip6-runs/synth-light-<id>
python3 scripts/lip6_campaign.py status --run-dir lip6-runs/synth-light-<id>
```

Validation requests four cores for four hours, builds the standalone checker,
runs its quick self-test and the five Python fixtures, runs the separate cover
gate, exhausts the two positive provenance controls, builds/tests `lasso_check`,
and checks YES/NO disjointness on 100,000 algorithms. It writes
`cluster/runs/validation-passed.json` only after everything succeeds.

To queue the whole implemented campaign, including validation:

```sh
python3 scripts/lip6_campaign.py submit all --run-dir lip6-runs/synth-light-<id> \
    --cores 24 --cover-cores 12 --shards 96 --chunk 4096 --walltime 1000:00:00
```

There are three OAR jobs. Census and cover both depend on the validation job
ending **and** check its success marker against the snapshot digest. They then
run independently. These defaults request at most 36 cores on two nodes after
validation. Adjust them to availability and measured memory use. `1000` hours
is the batch limit recorded in the supplied setup repository, not an estimate
of runtime; verify the live cluster accepts it. Jobs release their resources
as soon as they finish. No worker derives its thread count from the physical
CPU count, which would exceed a partial OAR allocation.

To run only cover after deploying a corrected launcher, queue fresh validation
and cover together, without repeating a completed census:

```sh
python3 scripts/lip6_campaign.py submit cover --with-validation --interactive \
    --run-dir lip6-runs/synth-light-<new-id> --cover-cores 12
```

The existing Linux binary bundle can be reused when its compiled sources are
unchanged. Keep the old deployment directory for the completed census results.
The validation gate exercises cover through `run.sh`, including its working
directory and data-file paths. Both bare `phase0`/`sweep` and the older dashed
forms are accepted by the shell driver and translated to the binary's bare
subcommands.

If submission stops after returning a validation job ID, keep that deployment
directory and check `oarstat -u` on the login node. Captured scheduler and SSH
errors are now printed, and accepted job IDs are saved immediately rather than
only after all three submissions finish. A connection lost without a job ID
can still leave an accepted job: check the scheduler before retrying.
Once you have checked that the missing jobs were not accepted, continue with:

```sh
python3 scripts/lip6_campaign.py submit remaining --interactive \
    --after <validation-job-id> --run-dir lip6-runs/synth-light-<id>
```

This submits census and cover with the existing validation dependency, skipping
any accepted jobs already present in the local submission record. It does not
submit validation again. These submission fixes are local; the deployed source
snapshot can stay as it is.

The census runs, in order:

```text
n3-rule -> n3-rule-atomic -> n2-classl -> n2-atomic -> n2-atomic-all
-> n4-opp-regular -> n3-exhaustive -> n4-free-regular (only if GAINED > 0)
```

Each job is probed on its compute node immediately before execution, uses the
existing shard supervisor and checkpoint audit, and rechecks its regular-light
winners with safe lights. The launcher requires the safe PASS count to be zero
and the complete winner population to have been checked. A failed gate or audit
stops that worker. GAINED/LOST results are retained for research review; the
launcher does not edit or publish the paper.

Cover independently re-derives and cross-checks the 537 apart parts, samples
their cost, then sweeps all co-located fillings. It uses one `0/1` shard with
the allocated number of worker threads, so parts are assigned dynamically
within the node. Phase 0 uses at most four threads to limit the memory needed
by its 12.8-million-state searches. It audits the result and replays emitted certificates with
the independent Python validator. The wrapper requires `SPACE EXHAUSTED`
because the embedded cover audit currently returns zero even when incomplete.
Output caps and UNKNOWN budget/cap categories remain explicitly recorded.

## Logs, results, and resume

On the server, inside the snapshot directory:

```text
cluster/runs/oar/             OAR stdout/stderr, named by job ID
cluster/runs/logs/            build, gate, probe, stage and audit logs
cluster/runs/*-status.json    worker status and any failure reason
cluster/runs/census/<job>/    checkpoints, per-shard logs, YES sets and audits
cluster/runs/cover/           phase-0 checkpoint, sweep records and certificates
```

The census keeps **96 shards** and a **4096-candidate checkpoint chunk** by
default, regardless of concurrent cores. For a walltime interruption, resubmit
the appropriate worker with the same source snapshot, shard count and chunk:

```sh
python3 scripts/lip6_campaign.py submit census --run-dir lip6-runs/synth-light-<id> --cores 24
python3 scripts/lip6_campaign.py submit cover --run-dir lip6-runs/synth-light-<id> --cover-cores 12
```

A file lock refuses overlapping workers of the same mode. Census resumes at
chunk boundaries. Cover submitted as above resumes at apart-part boundaries:
interruption discards the currently unfinished part, which can represent weeks
of work, and more threads do not split one part. Submit cover with
`--cover-split` instead (next section): it then resumes at a unit of at most a
few hours, and the threads share one part. Measure on LIP6 before
claiming a completion date. **Do not resume a VOID/provenance failure**; inspect
and resolve its cause. Source changes require a fresh deployment directory.

Retrieve the run without deleting either copy:

```sh
rsync -az --partial hpc:lip6-runs/synth-light-<id>/cluster/runs/ cluster/runs/lip6-results/
```

## Finishing the cover sweep in units

The first cover job (1414150, 12 cores on `big19`) was killed at its 1000-hour
walltime on 2026-11-30. Its results file holds **503 complete apart parts** and
one `INCOMPLETE` record (part 400, stopped by `--max-leaves`). The twelve parts
in flight were lost, among them part 77 after 41.7 days and part 278 after 27.8
days. Resubmitting that job as it was would walk those two from zero again, and
neither fits in 1000 hours.

The sweep can now be cut into units (`campaign-settle/README.md` §7.1). The 34
apart parts the first results file does not hold are swept by a fresh
deployment, into a results file of their own:

```sh
# the source changed, so the executables are rebuilt; the first bundle is kept
python3 scripts/build_lip6_linux.py --output cluster/runs/linux-x86_64-units
python3 scripts/lip6_campaign.py deploy --prebuilt cluster/runs/linux-x86_64-units
python3 scripts/lip6_campaign.py submit cover --with-validation \
    --run-dir lip6-runs/synth-light-<new-id> --cover-cores 32 --cover-split 5 \
    --cover-only 77,278,400,448,486,489,504,506,510,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536
```

* `--cover-split 5` cuts each part into 9^5 = 59 049 units of 6 561 fillings.
  A unit costs at most about 2.4 hours at the slowest rate seen (1.33 s a
  filling, part 77), and that is what a kill loses per thread.
* `--cover-only` is the list of parts with no `END ... complete` line in the
  first results file, read from that file on 2026-12-01.
* `--cover-cores 32` needs one `big` node with 32 free cores (the 40- and
  48-core nodes). `/nodes=1` is kept: the units of a part share their patterns
  inside one process. Use 24 if no such node is free.

**To resume after a kill, submit cover again in the same directory**, without
`--with-validation`:

```sh
python3 scripts/lip6_campaign.py submit cover --run-dir lip6-runs/synth-light-<new-id> \
    --cover-cores 32
```

The first cover job of a deployment writes its split and its list to
`cluster/runs/cover-options.json`, and a later job reads them back. A
resubmission therefore needs neither option, and one given other ones stops
before it reaches the checker. The checker would refuse them too: a results
file names its split and its list in its first lines. The core count may change
between submissions.

The job begins as every cover job does: the self-test, phase 0 and the census
run again under the new build before the sweep starts. Together they took
about two hours on the first deployment.

The progress lines keep their shape. A part in progress prints, at most every
five minutes, the line the old sweep printed from inside a part, now about the
units of it that are in the file, with `units done/59049` at the end; its
seconds are core-seconds. A finished part prints its `[k/34] apart ...` line.

The first deployment directory holds the 503 parts of build
`bd9eeaf46342c481`. The final statement is over the two results files, of two
builds, and is to be reported as such.

### Outcome (2026-12-18)

The second cover job (1422988, build `8a7c78a2f8f325d8`, 24 hardware threads on
`big6`, `--cover-split 5`) ended normally on 2026-12-18 at 14:48 CET after
408 hours (exit code 0), well inside its walltime. All 34 parts are complete,
with 2 007 666 units of 2 007 666, and the sweep reports `SPACE EXHAUSTED`. The
job's own audit re-checked 31 376 recorded replays of borrowed refutations, with
no failure. Its 272 certificates all replay under
`scripts/check_certificate_n.py --light regular`; 136 of them are against
fillings that the sweep refuted by coverage alone.

With the first job, every one of the 537 × 9^9 algorithms of the residue is now
accounted for. Nothing merges the two files: the figures below add the
`COUNTS` records of the 503 complete parts of the first file to the summary of
the second.

| | first job (1414150) | second job (1422988) | both |
|---|---:|---:|---:|
| apart parts | 503 | 34 | 537 |
| fillings | 194 872 505 967 | 13 172 296 626 | 208 044 802 593 |
| NO (refuted) | 193 271 904 090 | 12 856 423 842 | 206 128 327 932 |
| … of them by a run of their own | 504 293 | 13 550 | 517 843 |
| YES (rigid motion) | 1 586 981 241 | 306 188 748 | 1 893 169 989 |
| UNDECIDED, quotient graph exhausted | 2 283 228 | 0 | 2 283 228 |
| UNDECIDED, state budget reached | 11 042 163 | 9 684 036 | 20 726 199 |
| UNDECIDED, successor cap reached | 295 245 | 0 | 295 245 |

* Certified fillings occur in 534 of the 537 parts. The exceptions are part 22
  (first job) and parts 77 and 278: every filling of the last two that a
  checker had to look at, 2 834 352 and 4 960 116 of them, stopped at the state
  budget. They were also the costliest parts, at 87 and 163 thread-days.
* UNDECIDED is non-empty in 30 parts. It is not evidence that an algorithm
  works (§2.2 of the campaign README), and it is never added to YES.
* A YES is a theorem about rigid motion only. The non-rigid column is reported
  measured and is empty; nothing here is a non-rigid theorem.
* The first deployment directory is no longer on the cluster. A copy of it,
  with its 7.3 GB results file, is archived off the cluster. On 2026-12-18 that
  file was re-audited offline with `runs/audit-cover-checkpoints.py` and the
  build of the same fingerprint (`bd9eeaf46342c481`): its 503 complete parts
  re-check (counts summing to 9^9, the 127 706 recorded replays of borrowed
  refutations, none failed) and all 794 of its certificates replay under
  `scripts/check_certificate_n.py --light regular`. With the second job's 272,
  1 066 certificates in all, none failed.

## Work still absent from the executable campaign

The five-colour regular control has unresolved provenance (§5.2 of the campaign
README) and is deliberately excluded. The non-rigid refuter changes described
in §6 and the Promela repair/SPIN battery described in §8 are not implemented
by this launcher. Running the available workers does not complete those
research tasks or establish a non-rigid theorem.

## Portability and gate repairs made for this deployment

Two Python fixtures now resolve `scripts/` relative to their own files instead
of using the laptop's `/Users/tixeuil/...` path. The cover prototype fixture was
copied from the older relation with an obsolete UNDECIDED expectation. For this
prototype, the current independent Python `AbsSpec(variant='spec')` and the
campaign's corrected rigid column both return PASS; the shipped column does
not certify it and the lasso search does not refute it. The gate now checks
all three assertions explicitly. Checker transition semantics are unchanged.
This source edit changes the build ID, so existing checkpoints are incompatible.
The existing disjointness driver also passed `-L` to `lasso_check` after drawing
distance-aware algorithms: it rejected all input with “18 guards, model expects
9”. The driver now uses the matching distance-aware model for both checkers.
The launcher creates output parents before the fixture gate writes its logs.
