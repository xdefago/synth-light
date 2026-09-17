# Exhaustive five-colour campaign

A self-contained, dependency-free program for running the five-colour search to
completion on a server. It is a deployable extract of `../src/bin/fast_check.rs`:
same model, same semantics, same verdicts, plus what a multi-day run needs —
sharding, checkpointing with resume, and a cap on how much output is written.

## What "fully exhaustive" can mean here

Three different spaces are worth naming, because only two of them are reachable.

| space | size | feasible? |
|---|---|---|
| all class-L five-colour algorithms | `15^25 ≈ 8.5 × 10²⁹` | no, and not by any hardware |
| the cyclic phase rule, clauses 1–3 (`--level free`) | `10 896 201 253 125` | **yes — about 88 core-days** |
| the same plus clause 4 (`--level opp`) | `5 904 900 000` | yes — about 12 core-days |

The unrestricted space is out of reach by twenty orders of magnitude; getting at
it would need a different method entirely (lazy, counter-example-guided
enumeration over partial algorithms), not more cores. So "fully exhaustive" below
means **exhaustive over the cyclic phase rule**, which is the level at which the
note's five-colour rows are currently only uniform samples.

`--level free` is the one to run: it assumes only clauses 1–3, which are
established exhaustively at three colours. `--level opp` additionally assumes
clause 4, which is mined from the four-colour solutions rather than proved, so it
is the weaker statement — but it is 1850× smaller and a good warm-up.

## Build

Needs nothing but a Rust compiler. No cargo, no crates.io, no network.

```bash
rustc -O -o campaign campaign.rs
```

Tested with rustc 1.95; anything from 1.63 on should work. If the server has
cargo but no network, this still avoids the problem entirely — there are no
dependencies to fetch.

## Verify the binary before launching

```bash
./campaign --selftest          # ~2 s
./campaign --selftest full     # ~9 min, single-threaded
```

The quick test reproduces the published verdicts (Reg6, Reg4 and Regular3 solve
ASYNC with regular lights; Reg4 and Regular3 fail with safe lights) and the seven
three-colour solutions. The full test additionally reproduces the 39 182
four-colour solutions and the four-colour safe-light zero. If these pass, the
binary on the server is the one that was cross-validated against SPIN.

## The campaign

**Run safe lights first.** That is the open question; five-colour regular lights
is already known to be richly solvable (a measured density of 1.5 × 10⁻² on the
`opp` level), so its campaign yields a census rather than an answer, and an
enormous one — expect on the order of 10⁸ solutions, several gigabytes if you
write them all out.

```bash
# the open question: safe lights, exhaustive over clauses 1-3
./campaign --colors 5 --level free --light safe \
           --out solutions-safe.txt --state state-safe.txt

# the census: regular lights — count only, do not write 10^8 lines
./campaign --colors 5 --level free --light regular --max-record 0 \
           --state state-regular.txt --out /dev/null
```

With safe lights the program first applies the regular-light check as a
pre-filter, which is sound (correctness with safe lights implies correctness with
regular lights) and cheaper, so the two campaigns cost about the same.

## Cost, and calibrating it on your hardware

Measured on an 8-core Apple M2, on a uniform random sample of the space:
**≈ 0.7 µs per candidate per core**, hence

- `--level free`: 1.09 × 10¹³ candidates ≈ **88 core-days**
- `--level opp`: 5.9 × 10⁹ candidates ≈ 12 core-days

so roughly 33 h on 64 cores, 17 h on 128, 8 h on 256.

The cost is not uniform across the space: measured over contiguous slices of
10⁹ candidates it ranged from 0.31 to 1.05 µs, because regions dense in solutions
spend much more time in the full ASYNC check. Contiguous slices are therefore a
poor predictor. To calibrate, time a few scattered shards and take the worst:

```bash
for s in 1111 3333 7777; do
  time ./campaign --colors 5 --level free --light safe \
       --shard $s/10000 --out /dev/null --state /tmp/cal-$s
done
```

Each is 1/10000 of the whole run.

## Using all the cores

By default the program runs one worker thread per available core — on Linux
`available_parallelism` honours cgroup CPU quotas and `sched_setaffinity`, so
under SLURM, a container or `taskset` it takes the share you were actually
given rather than the whole machine. Override with `--threads N`.

Measured scaling on an 8-core box (4 performance + 4 efficiency cores, so the
second half is inherently slower than the first):

| threads | 1 | 2 | 4 | 8 |
|---|---|---|---|---|
| speed-up | 1.00x | 1.93x | 3.60x | 5.39x |

There is no shared state on the hot path — each thread owns its checker and
takes work from one atomic counter once per chunk — so a homogeneous server
should scale close to linearly. Two things are worth checking on yours:

* **Scaling past 8 cores was not measurable here.** The numbers above come from
  an 8-core laptop, so nothing above that has been tested. The inner loop keeps
  no shared state, but it does allocate on the SSYNC path (0.2% of candidates),
  which relies on your allocator having per-thread arenas — glibc does. Spend a
  minute measuring the curve before committing days:

  ```bash
  for t in 1 8 32 64 128; do
    rm -f /tmp/sc; printf "%4s threads: " $t
    /usr/bin/time -f %e ./campaign --colors 5 --level free --light safe \
        --threads $t --shard 1111/100000 --out /dev/null --state /tmp/sc 2>&1 >/dev/null
  done
  ```

  If it flattens out well below the core count, run several processes with
  `--shard` instead of one process with all the threads — they share nothing.
* **Hyperthreads.** The inner loop is memory-latency bound, so SMT usually
  helps, but the same measurement settles it for your machine.
* **Chunk size.** Work is handed out in chunks, auto-sized so that each thread
  gets about 256 of them; the program prints the figure on startup. That is the
  right behaviour for the `free` level (10 million chunks) and it is what stops
  a smaller space such as `--level opp` from leaving most of a 256-core machine
  idle. Override with `--chunk` only if the printed count per thread is under
  ~50.

**Memory**, measured at five colours: about **6 MB per thread** for regular
lights and **12 MB** for safe lights, which keeps a second checker for the
pre-filter. So a 256-thread safe run needs roughly 3 GB. Six colours is about
four times that per thread.

## Sharding across machines

`--shard I/N` takes a contiguous slice of the index space. The slices partition
it exactly, so the union of the outputs of shards `0/N` … `N-1/N` is the result
of the whole run. Each shard needs its own `--out` and `--state`.

```bash
# on machine i of 10
./campaign --colors 5 --level free --light safe --shard $i/10 \
           --out solutions-safe-$i.txt --state state-safe-$i.txt
```

`run.sh` does this for one multi-core box.

## Resume

The program checkpoints to `--state` every half second, writing the position
below which everything is certainly finished. If it is killed — or the machine
reboots — just start it again with the same arguments: it reads the checkpoint
and continues. Re-running a finished shard prints `shard already complete` and
exits.

Because the checkpoint is a low-water mark over the chunks still in flight,
resuming re-does at most `threads × chunk` candidates, so a handful of solutions
may be written twice. Deduplicate at the end:

```bash
sort -u solutions-safe-*.txt > solutions-safe.txt
```

The `solutions` count printed at the end of a resumed shard covers only the part
scanned in that invocation; the authoritative count is `wc -l` on the
deduplicated output.

## Output

Solutions are appended as code strings in the project's own format, so they feed
straight back into the repository's tooling for independent confirmation:

```bash
./target/release/fast_check -L full 5 --light safe verify "<code>" --promela \
  | ./target/release/model_check_algo --sched async-safe -a /dev/stdin
```

Any solution found should be re-verified with SPIN before it is believed.

## Options

```
--colors K            palette size (default 5, max 8)
--level L             free | opp | sub | strict     (default free)
--light L             regular | safe | atomic       (default regular)
--threads N           worker threads (default: all cores)
--shard I/N           run only shard I of N (default 0/1)
--out FILE            append solutions here
--state FILE          checkpoint file
--progress SECS       progress line interval (default 300)
--max-record N        stop writing solutions after N, keep counting (default 10^6)
--chunk N             work unit size (default 1048576)
--selftest [full]     known-answer tests, then exit
```

`--level sub` and `--level strict` exist for completeness but are **empty from
four colours on**, for the structural reason given in the note (an opposite pair
of colours freezes both robots). Running them proves nothing.
