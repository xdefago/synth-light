#!/bin/sh
# One multi-core box, one campaign.  Cuts the space into NSHARDS contiguous
# shards and runs them JOBS at a time, each with its own output and checkpoint,
# so a kill -TERM or a reboot costs at most the chunks that were in flight.
#
#     ./run.sh <colors> <regular|safe|atomic> [outdir]
#
# Environment:
#     JOBS      concurrent shards            (default: all cores)
#     THREADS   worker threads per shard     (default 1)
#     NSHARDS   shards to cut the space into (default: 64 * JOBS)
#     BUDGETS   ASYNC state budgets          (default 20000,400000)
#     LEVEL     free | opp | sub | strict    (default free = clauses 1-3)
#     SELFTEST  quick | full                 (default quick)
#     EXTRA     extra flags passed through
#
# Safe to re-run: every shard picks up from its own checkpoint, and a finished
# one re-prints its totals from that checkpoint rather than going quiet.  What
# is NOT safe, and is refused with exit 2 rather than half-done, is re-running
# an existing directory with a different NSHARDS, BUDGETS, LEVEL, LIGHT,
# palette -- or a different BINARY: the checkpoints record a hash of the source
# alongside the settings.  Use a fresh directory for any of them.
#
# That last one is why a fix cannot be applied in the middle of a campaign.
# Before the source was recorded, a rebuilt binary pointed at a finished
# directory printed the OLD build's totals as its own result and --audit still
# said COMPLETE: a build with a deliberately broken state quotient was made to
# report a clean run it had never performed.  Any source edit, including a
# comment, now needs a fresh directory -- and --audit needs the same build that
# wrote the checkpoints.
#
# Why many small shards rather than one process with every thread: the shards
# share nothing, they checkpoint independently, and a machine that dies loses
# only the shards that were running.  It also lets the operator watch the rate
# stabilise before committing weeks.
#
# ---------------------------------------------------------------------------
# WHAT THIS SCRIPT IS CAREFUL ABOUT, AND WHY
#
# The only conclusion a campaign like this can reach is "N survivors over the
# WHOLE space".  A driver that cannot tell a complete campaign from a mutilated
# one therefore cannot tell a result from nothing, and an undercount looks
# exactly like a genuinely empty space.  Two ways of getting that wrong were
# found in the first version of this script and both are fixed here:
#
#   * a shard that died was silently dropped.  Shards were launched with `&`
#     and reaped with a bare `wait`, which in POSIX sh returns 0 whatever the
#     children did, so `set -eu` never fired.  Forcing one shard of eight to
#     fail produced a confident `survivors: 0` with stage totals summing to
#     17 222 of a 19 683-candidate space.  Here every shard's exit status is
#     captured in its own rc- file and checked by name.
#
#   * the coverage numbers were destroyed by resume, which is the mode the
#     checkpointing exists for.  Logs were opened with `>`, so a re-run
#     truncated the logs of the shards that were already finished, and those
#     shards printed nothing.  A third, fully complete run of the same
#     directory reported every stage as zero -- a finished campaign presenting
#     exactly like one that had scanned nothing.  Here the logs are appended
#     to, and, more importantly, the campaign-level numbers come from
#     `--audit`, which reads the checkpoint files and not the logs.
#
# The checkpoints are the coverage proof: each one names the space, the shard
# and the checker settings it belongs to, and carries the stage totals of the
# prefix it has finished.  `--audit` re-derives the shard boundaries, refuses a
# checkpoint that does not match, and exits nonzero unless the per-shard scans
# sum to the size of the space.  That survives any number of restarts.
#
# Plain POSIX sh: no `wait -n`, no arrays, no process substitution, because
# /bin/sh on the server may well be dash.
set -eu

N=${1:?usage: run.sh <colors> <regular|safe|atomic> [outdir]}
LIGHT=${2:?}
DIR=${3:-results-$N-$LIGHT}
JOBS=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}
THREADS=${THREADS:-1}
NSHARDS=${NSHARDS:-$((64 * JOBS))}
BUDGETS=${BUDGETS:-20000,400000}
LEVEL=${LEVEL:-free}
SELFTEST=${SELFTEST:-quick}
EXTRA=${EXTRA:-}

[ "$JOBS" -ge 1 ] 2>/dev/null || { echo "JOBS must be a positive integer" >&2; exit 2; }
[ "$THREADS" -ge 1 ] 2>/dev/null || { echo "THREADS must be a positive integer" >&2; exit 2; }
[ "$NSHARDS" -ge 1 ] 2>/dev/null || { echo "NSHARDS must be a positive integer" >&2; exit 2; }

HERE=$(cd "$(dirname "$0")" && pwd)
BIN=$HERE/campaign_dual
[ -x "$BIN" ] || { echo "build it first: rustc -O -o campaign_dual campaign_dual.rs" >&2; exit 1; }

# Never launch a campaign on a binary that has not answered the known answers.
# The quick pass includes the three semantic controls -- readable colours,
# readable positions, state quotient -- which are the only controls that can
# exist for the safe-light path, plus the controls that separate this checker
# from one that says NO when its budget runs out and from one that awards `exh`
# to a search run against a restricted adversary; run `--selftest full` once per
# machine before the first launch for the two large positive controls as well.
# Any FAILED line means do not launch: an unsoundness banner says the
# refutations would be worthless, and the ABSENCE of one only says this suite
# could not tell.
echo "== self-test ($SELFTEST) =="
if [ "$SELFTEST" = full ]; then
  "$BIN" --selftest full || { echo "SELF-TEST FAILED - do not trust this build" >&2; exit 1; }
else
  "$BIN" --selftest || { echo "SELF-TEST FAILED - do not trust this build" >&2; exit 1; }
fi

mkdir -p "$DIR"
echo
echo "== $N colours, level $LEVEL, $LIGHT lights =="
echo "== $NSHARDS shards, $JOBS at a time, $THREADS threads each, budgets $BUDGETS =="

# One shard.  The subshell records the exit status in a file, because a bare
# `wait` cannot report it and `kill -0` cannot distinguish a live child from an
# unreaped zombie.  The rc- file is also what the slot scheduler polls.
launch() {
  i=$1
  rm -f "$DIR/rc-$i.txt"
  (
    # `set +e` matters: the subshell inherits errexit from the top of this
    # script, and with it a shard that exits nonzero would take the subshell
    # down BEFORE the status was recorded -- the failure would then look
    # exactly like the failure this whole mechanism exists to catch.  The trap
    # covers the catchable signals for the same reason.
    set +e
    trap 'echo 143 > "$DIR/rc-$i.txt"' HUP INT TERM
    # shellcheck disable=SC2086
    "$BIN" --colors "$N" --level "$LEVEL" --light "$LIGHT" --budgets "$BUDGETS" \
           --shard "$i/$NSHARDS" --threads "$THREADS" \
           --out "$DIR/survivors-$i.txt" --marks "$DIR/marks-$i.txt" \
           --state "$DIR/state-$i.txt" $EXTRA >> "$DIR/log-$i.txt" 2>&1
    echo $? > "$DIR/rc-$i.txt"
  ) &
  eval "pid_$i=\$!"
}

# Keep JOBS shards in flight -- topping the pool up on each two-second poll --
# rather than running fixed batches and waiting for the slowest member of each.  The cost of a shard varies by orders of magnitude
# across the space -- contiguous five-colour shards were measured 71x apart --
# so a batch that contains one expensive shard would leave the other cores idle
# for as long as it runs.
next=0
live=0
failed=""
lastdone=-1
while [ "$next" -lt "$NSHARDS" ] || [ "$live" -gt 0 ]; do
  while [ "$live" -lt "$JOBS" ] && [ "$next" -lt "$NSHARDS" ]; do
    launch "$next"
    next=$((next + 1))
    live=$((live + 1))
  done
  # poll for finished shards
  sleep 2
  i=0
  while [ "$i" -lt "$next" ]; do
    eval "p=\${pid_$i:-}"
    if [ -n "$p" ] && [ -f "$DIR/rc-$i.txt" ]; then
      wait "$p" 2>/dev/null || true
      rc=$(cat "$DIR/rc-$i.txt")
      eval "pid_$i="
      live=$((live - 1))
      if [ "$rc" != 0 ]; then
        failed="$failed $i"
        echo "  !! shard $i exited $rc -- see $DIR/log-$i.txt"
      fi
    fi
    i=$((i + 1))
  done
  # only when it changes: this loop polls every two seconds and a five-colour
  # campaign runs for weeks
  ndone=$((next - live))
  if [ "$ndone" != "$lastdone" ]; then
    echo "  ... $ndone/$NSHARDS shards finished, $live running"
    lastdone=$ndone
  fi
done

echo
if [ -n "$failed" ]; then
  echo "SHARDS THAT FAILED:$failed"
  echo "Their logs are $DIR/log-<i>.txt.  Re-running this script resumes them."
  echo
fi

# Survivors: the per-shard files are append-only, so they survive restarts.  A
# resumed shard re-scans at most (threads x chunk) candidates, so a handful of
# survivors can be written twice; the union is deduplicated.  The stage counts
# do NOT come from here -- they come from the checkpoints, via --audit, which
# is the only aggregate that is not destroyed by a restart.
cat "$DIR"/survivors-*.txt 2>/dev/null | sort -u > "$DIR/SURVIVORS.txt"

echo "=========================================================================="
# shellcheck disable=SC2086
"$BIN" --audit "$DIR" --colors "$N" --level "$LEVEL" --light "$LIGHT" \
       --budgets "$BUDGETS" --shard "0/$NSHARDS" $EXTRA && AUDIT=0 || AUDIT=$?
echo "=========================================================================="

# The binary's own --max-record warning, matched on its wording rather than on
# the flag name so a log that merely mentions the flag does not trip it.  The
# audit's SURVIVORS.txt cross-check would catch this too; naming the shard is
# more useful than a count mismatch.
if grep -l "were NOT written" "$DIR"/log-*.txt >/dev/null 2>&1; then
  echo
  echo "*** At least one shard hit --max-record: its counts are exact and its"
  echo "*** survivor file is short.  See:"
  grep -l "were NOT written" "$DIR"/log-*.txt 2>/dev/null | sed 's/^/      /'
  AUDIT=1
fi

if [ -n "$failed" ] || [ "$AUDIT" != 0 ]; then
  echo
  echo "##########################################################################"
  echo "##  INCOMPLETE CAMPAIGN -- the numbers above are not a result.           ##"
  echo "##  Re-run this script in the same directory to resume, then audit again.##"
  echo "##########################################################################"
  exit 1
fi

echo
echo "survivors: $(grep -c . "$DIR/SURVIVORS.txt" || true)   -> $DIR/SURVIVORS.txt"
echo
echo "Only 'exh' means the checker looked and found nothing; 'rexh' means it"
echo "exhausted a graph built against a RESTRICTED adversary, and 'trunc'/'cap'"
echo "mean it was cut off.  Survivors are the algorithms this program did not"
echo "refute, which is not evidence that they work.  For that, ask the other"
echo "checker:"
echo "  ../target/release/fast_check -L full $N --light $LIGHT verify \"<code>\""
echo
echo "To re-read the coverage at any time, without re-running anything:"
echo "  $BIN --audit $DIR --colors $N --level $LEVEL --light $LIGHT \\"
echo "        --budgets $BUDGETS --shard 0/$NSHARDS"
echo
echo "NOTE for schedulers with a short kill timeout: the checkpoint watermark"
echo "cannot advance past the slowest chunk still in flight, so a process that"
echo "is killed more often than its slowest chunk takes makes no forward"
echo "progress at all.  If that happens, lower --chunk (EXTRA='--chunk 20000')"
echo "or raise the kill timeout.  Resume itself stays exact either way."
