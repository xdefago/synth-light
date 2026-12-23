#!/bin/sh
# Drive campaign_recheck on a server.  No cargo, no crates.io, no network.
#
#   ./run.sh selftest [full]        the controls; everything below gates on them
#   ./run.sh jobs                   the job table and what is deliberately absent
#   ./run.sh probe [job] [samples]  measured per-candidate cost, projected
#   ./run.sh run <job> [NSHARDS]    the job itself, sharded and resumable
#   ./run.sh audit <job> [NSHARDS]  re-read the checkpoints without running
#   ./run.sh disjoint <K> [seed]    YES/NO disjointness against lasso_check
#
# Environment:
#   OUT        output directory              (default: out)
#   JOBS       concurrent shards             (default: all cores)
#   THREADS    worker threads per shard      (default 1)
#   CHUNK      candidates per checkpoint     (default 16384)
#   SELFTEST   quick | full                  (default quick)
#   EXTRA      extra flags passed through
#
# ---------------------------------------------------------------------------
# WHY THIS SCRIPT IS SHAPED THE WAY IT IS
#
# The only conclusion a job here can reach is "N under the shipped relation, M
# under the corrected one, over the WHOLE space".  A driver that cannot tell a
# complete run from a mutilated one therefore cannot tell a result from nothing,
# and an undercount looks exactly like a space that genuinely lost its
# solutions.  Two ways of getting that wrong were found in this project's first
# campaign driver and both are avoided here:
#
#   * a shard that died was silently dropped, because shards were launched with
#     `&` and reaped with a bare `wait`, which in POSIX sh returns 0 whatever the
#     children did.  Here every shard's exit status goes into its own rc- file
#     and is checked by name.
#
#   * resume destroyed the coverage numbers, because logs were opened with `>`
#     and a re-run truncated the logs of the shards that had already finished.
#     Here logs are appended to, and the campaign-level numbers come from
#     `audit`, which reads the checkpoints and not the logs.
#
# The checkpoints are the coverage proof: each names the job, the shard, the
# chunk size and a hash of campaign_recheck.rs itself, and carries the stage
# totals of the prefix it has finished.  Any source edit, including a comment,
# changes that hash and forces a fresh directory rather than letting a rebuilt
# binary print an older build's totals as its own result.
#
# Plain POSIX sh: no `wait -n`, no arrays, no process substitution, because
# /bin/sh on the server may well be dash.
set -eu
cd "$(dirname "$0")"

BIN=./campaign_recheck
SRC=campaign_recheck.rs
OUT=${OUT:-out}
JOBS=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}
THREADS=${THREADS:-1}
CHUNK=${CHUNK:-16384}
SELFTEST=${SELFTEST:-quick}
EXTRA=${EXTRA:-}

build() {
    if [ ! -x "$BIN" ] || [ "$SRC" -nt "$BIN" ]; then
        echo "building: rustc -O -o $BIN $SRC"
        rustc -O -o "$BIN" "$SRC"
    fi
}

# The self-test is not advisory.  It carries the controls that separate a build
# whose transcription of `fast_check` no longer reproduces the defect (and whose
# re-derived published numbers would therefore mean nothing), a build whose
# corrected relation drops an exact transition, and a build whose differential
# is not looking at all, from a build that can be trusted.  Any FAILED line
# means do not launch.  The ABSENCE of one only says this suite could not tell.
gate() {
    echo "== self-test ($SELFTEST) =="
    if [ "$SELFTEST" = full ]; then
        "$BIN" selftest --full || { echo; echo "SELF-TEST FAILED -- refusing to launch." >&2; exit 1; }
    else
        "$BIN" selftest || { echo; echo "SELF-TEST FAILED -- refusing to launch." >&2; exit 1; }
    fi
    echo
}

build
MODE=${1:-jobs}
shift || true

case "$MODE" in

selftest)
    if [ "${1:-}" = full ]; then
        exec "$BIN" selftest --full
    else
        exec "$BIN" selftest
    fi
    ;;

jobs)
    exec "$BIN" jobs
    ;;

probe)
    # Cheap, and the only honest basis for deciding whether a job is worth
    # launching: it measures this machine rather than quoting mine.
    JOB=${1:-}
    SAMPLES=${2:-10000}
    if [ -n "$JOB" ]; then
        exec "$BIN" probe "$JOB" --samples "$SAMPLES" $EXTRA
    else
        exec "$BIN" probe --samples "$SAMPLES" $EXTRA
    fi
    ;;

run)
    JOB=${1:?usage: run.sh run <job> [NSHARDS] [outdir]}
    NSHARDS=${2:-$JOBS}
    OUT=${3:-$OUT}
    [ "$JOBS" -ge 1 ] 2>/dev/null || { echo "JOBS must be a positive integer" >&2; exit 2; }
    [ "$NSHARDS" -ge 1 ] 2>/dev/null || { echo "NSHARDS must be a positive integer" >&2; exit 2; }
    gate
    mkdir -p "$OUT"
    echo "== job $JOB, $NSHARDS shards, $JOBS at a time, $THREADS thread(s) each =="
    echo "== out $OUT, chunk $CHUNK =="
    echo

    # One shard.  The subshell records its exit status in a file, because a bare
    # `wait` cannot report it and `kill -0` cannot tell a live child from an
    # unreaped zombie.  `set +e` matters: the subshell inherits errexit, and with
    # it a failing shard would take the subshell down BEFORE the status was
    # recorded -- the failure would then look exactly like the one this whole
    # mechanism exists to catch.  The trap covers the catchable signals.
    launch() {
        i=$1
        rm -f "$OUT/rc-$JOB-$i.txt"
        (
            set +e
            trap 'echo 143 > "$OUT/rc-$JOB-$i.txt"' HUP INT TERM
            # shellcheck disable=SC2086
            "$BIN" job "$JOB" --shard "$i/$NSHARDS" --threads "$THREADS" \
                   --chunk "$CHUNK" --out "$OUT" $EXTRA >> "$OUT/log-$JOB-$i.txt" 2>&1
            echo $? > "$OUT/rc-$JOB-$i.txt"
        ) &
        eval "pid_$i=\$!"
    }

    # Keep JOBS shards in flight, topping the pool up on each poll, rather than
    # running fixed batches and waiting for the slowest member of each: the cost
    # of a shard varies by orders of magnitude across these spaces, so a batch
    # holding one expensive shard would idle every other core for as long as it
    # runs.
    next=0; live=0; failed=""; lastdone=-1
    while [ "$next" -lt "$NSHARDS" ] || [ "$live" -gt 0 ]; do
        while [ "$live" -lt "$JOBS" ] && [ "$next" -lt "$NSHARDS" ]; do
            launch "$next"
            next=$((next + 1)); live=$((live + 1))
        done
        sleep 2
        i=0
        while [ "$i" -lt "$next" ]; do
            eval "p=\${pid_$i:-}"
            if [ -n "$p" ] && [ -f "$OUT/rc-$JOB-$i.txt" ]; then
                wait "$p" 2>/dev/null || true
                rc=$(cat "$OUT/rc-$JOB-$i.txt")
                eval "pid_$i="
                live=$((live - 1))
                if [ "$rc" != 0 ]; then
                    failed="$failed $i"
                    echo "  !! shard $i exited $rc -- see $OUT/log-$JOB-$i.txt"
                fi
            fi
            i=$((i + 1))
        done
        ndone=$((next - live))
        if [ "$ndone" != "$lastdone" ]; then
            echo "  ... $ndone/$NSHARDS shards finished, $live running"
            lastdone=$ndone
        fi
    done

    echo
    if [ -n "$failed" ]; then
        echo "SHARDS THAT FAILED:$failed"
        echo "Their logs are $OUT/log-$JOB-<i>.txt.  Re-running this script resumes them."
        echo
    fi

    # The YES lines are append-only, so they survive restarts; a resumed shard
    # re-scans at most one chunk, so a handful can be written twice and the union
    # is deduplicated.  The COUNTS do not come from here -- they come from the
    # checkpoints, via `audit`, which is the only aggregate a restart cannot
    # destroy.
    cat "$OUT"/yes-"$JOB"-*.txt 2>/dev/null | sort -u > "$OUT/YES-$JOB.txt" || true

    echo "=========================================================================="
    # shellcheck disable=SC2086
    "$BIN" audit --out "$OUT" --shards "$NSHARDS" --job "$JOB" --chunk "$CHUNK" \
        && AUDIT=0 || AUDIT=$?
    echo "=========================================================================="

    if grep -l "max-record" "$OUT"/log-"$JOB"-*.txt >/dev/null 2>&1; then
        echo
        echo "*** At least one shard hit --max-record: its COUNTS are exact and its"
        echo "*** YES file is SHORT.  See:"
        grep -l "max-record" "$OUT"/log-"$JOB"-*.txt 2>/dev/null | sed 's/^/      /'
        AUDIT=1
    fi

    if [ -n "$failed" ] || [ "$AUDIT" != 0 ]; then
        echo
        echo "##########################################################################"
        echo "##  INCOMPLETE -- the numbers above are not a result.                    ##"
        echo "##  Re-run this script in the same directory to resume, then audit again.##"
        echo "##########################################################################"
        exit 1
    fi

    echo
    echo "BOTH / LOST / GAINED, deduplicated:"
    for tag in BOTH LOST GAINED; do
        printf '  %-7s %s\n' "$tag" "$(grep -c "^$tag " "$OUT/YES-$JOB.txt" || true)"
    done
    echo "  -> $OUT/YES-$JOB.txt"
    echo
    echo "LOST means the shipped checker certified it and the corrected one does not."
    echo "That is NOT a refutation -- for one, ask the checker that exhibits an"
    echo "execution:"
    echo "    grep '^LOST ' $OUT/YES-$JOB.txt | cut -d' ' -f2 |"
    echo "        ../target/release/lasso_check -L full <n> --light <light> list"
    echo
    echo "GAINED means the corrected checker certifies it and the shipped one did not."
    echo "Each one is a NEW THEOREM, and it is a theorem about the RIGID model of"
    echo "Option R -- which is not the model paper/two-colour-impossibility.tex S2"
    echo "currently describes.  Do not publish a GAINED set before S2 is restated."
    ;;

audit)
    JOB=${1:?usage: run.sh audit <job> [NSHARDS] [outdir]}
    NSHARDS=${2:-$JOBS}
    OUT=${3:-$OUT}
    exec "$BIN" audit --out "$OUT" --shards "$NSHARDS" --job "$JOB" --chunk "$CHUNK"
    ;;

disjoint)
    # The central test of the repair, and the ONLY thing here that needs
    # anything outside this directory: `lasso_check`, the under-approximating
    # refuter, which is a cargo build in the parent repository.  It is kept
    # external on purpose -- re-implementing a refuter here would mean a second,
    # unvalidated artefact, and a disagreement between the two would then be
    # uninformative.
    #
    # YES and NO must be disjoint.  A PASS from campaign_recheck and a LIVELOCK
    # from lasso_check on the same algorithm is a contradiction in the same
    # (rigid) model, and that pair is exactly what the defect produced.
    K=${1:-100000}
    SEED=${2:-1}
    LASSO=${LASSO:-../target/release/lasso_check}
    APART=${APART:-../campaign-cover/residue-3col-regular.txt}
    gate
    mkdir -p "$OUT"
    if [ ! -x "$LASSO" ]; then
        echo "lasso_check not found at $LASSO." >&2
        echo "Build it in the parent repository:  cargo build --release --bin lasso_check" >&2
        exit 1
    fi
    AF=""
    if [ -f "$APART" ]; then
        AF="--apart-from $APART"
        echo "== drawing $K three-colour distance-aware algorithms, hard apart parts from $APART =="
    else
        echo "== drawing $K three-colour distance-aware algorithms, uniform (no residue file) =="
        echo "== NOTE: a uniform population has a YES rate near zero, so the test is weak. =="
    fi
    # shellcheck disable=SC2086
    "$BIN" draw -n 3 --algorithms "$K" --seed "$SEED" $AF > "$OUT/pop.txt"
    echo "== campaign_recheck, corrected relation =="
    "$BIN" list -n 3 --light regular --relation corrected < "$OUT/pop.txt" > "$OUT/pop.fc2"
    grep '^PASS ' "$OUT/pop.fc2" | cut -d' ' -f2 | sort -u > "$OUT/pop.yes"
    NYES=$(grep -c . "$OUT/pop.yes" || true)
    echo "   YES: $NYES of $K"
    echo "== lasso_check on the YES set only (a NO anywhere else proves nothing here) =="
    if [ "$NYES" -gt 0 ]; then
        "$LASSO" full 3 --light regular list < "$OUT/pop.yes" > "$OUT/pop.la"
        NBAD=$(grep -c '^LIVELOCK' "$OUT/pop.la" || true)
    else
        : > "$OUT/pop.la"
        NBAD=0
    fi
    echo
    echo "=========================================================================="
    echo "drawn            : $K"
    echo "YES (corrected)  : $NYES"
    echo "of those, NO     : $NBAD"
    if [ "$NBAD" = 0 ]; then
        echo
        echo "No YES and NO pair.  Note what that is worth: a zero is only as strong as"
        echo "the population it was measured on.  Report the YES count beside it -- a"
        echo "population with few PASSes cannot exhibit the contradiction either way."
    else
        echo
        echo "######################################################################"
        echo "##  $NBAD ALGORITHMS ARE BOTH PROVED AND REFUTED.                      "
        echo "##  One of the two checkers is unsound.  Stop and read $OUT/pop.la.   "
        echo "######################################################################"
        exit 1
    fi
    echo "=========================================================================="
    ;;

*)
    "$BIN" 2>&1 | head -40
    exit 2
    ;;
esac
