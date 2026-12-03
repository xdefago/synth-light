#!/bin/sh
# Drive campaign_settle on a server.  No cargo, no crates.io, no network.
#
#   ./run.sh selftest [full]        the controls; everything below gates on them
#   ./run.sh fixtures               the five exhibited-execution replays
#   ./run.sh jobs                   the job table and what is deliberately absent
#   ./run.sh probe [job] [samples]  MEASURED per-candidate cost, projected
#   ./run.sh run <job> [NSHARDS]    one census job, sharded and resumable
#   ./run.sh audit <job> [NSHARDS]  re-read the checkpoints without running
#   ./run.sh resafe <job> [outdir]  re-verify a job's winners with --light safe
#   ./run.sh cover <args ...>       (C), open question 4 -- campaign_cover's CLI
#   ./run.sh disjoint <K> [seed]    YES/NO disjointness against lasso_check
#
# Environment:
#   OUT        output directory              (default: out)
#   JOBS       concurrent shards             (default: all cores)
#   THREADS    worker threads per shard      (default 1)
#   CHUNK      candidates per checkpoint     (default 16384)
#   SELFTEST   quick | full                  (default quick)
#   PYTHON     interpreter for the fixtures  (default python3)
#   EXTRA      extra flags passed through
#   PREBUILT   1: require the supplied binary, never invoke rustc
#
# ---------------------------------------------------------------------------
# WHY THIS SCRIPT IS SHAPED THE WAY IT IS
#
# Lifted from campaign-recheck/run.sh, which took its shard supervision from
# campaign-dual/run.sh.  The only conclusion a job here can reach is "N under
# each of four relations, over the WHOLE space", so a driver that cannot tell a
# complete run from a mutilated one cannot tell a result from nothing, and an
# undercount looks exactly like a space that genuinely lost its solutions.  Two
# ways of getting that wrong were found in this project's first campaign driver
# and both are avoided here:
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
# chunk size and a hash of campaign_settle.rs itself, and carries the stage
# totals of the prefix it has finished.  Any source edit, including a comment,
# changes that hash and forces a fresh directory rather than letting a rebuilt
# binary print an older build's totals as its own result.
#
# Plain POSIX sh: no `wait -n`, no arrays, no process substitution, because
# /bin/sh on the server may well be dash.
set -eu
cd "$(dirname "$0")"

BIN=./campaign_settle
SRC=campaign_settle.rs
OUT=${OUT:-out}
JOBS=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}
THREADS=${THREADS:-1}
CHUNK=${CHUNK:-16384}
SELFTEST=${SELFTEST:-quick}
PYTHON=${PYTHON:-python3}
EXTRA=${EXTRA:-}

build() {
    if [ "${PREBUILT:-0}" = 1 ]; then
        [ -x "$BIN" ] || { echo "prebuilt executable missing: $BIN" >&2; exit 1; }
        return
    fi
    if [ ! -x "$BIN" ] || [ "$SRC" -nt "$BIN" ]; then
        echo "building: rustc -O -o $BIN $SRC"
        rustc -O -o "$BIN" "$SRC"
    fi
}

# ---------------------------------------------------------------------------
# The fixtures.  Five replays of EXHIBITED executions, in the repository's own
# Python, sharing no code with this binary.  They are what stops a future edit
# from quietly restoring the hard-coded progress argument that this campaign
# removed, and they are cheap: about half a second in total.
#
# A fixture that cannot be run is reported SKIPPED and counted as a failure of
# the gate, not as a pass.  A gate that cannot see is not a gate.
fixtures() {
    echo "== fixtures: the exhibited executions, replayed =="
    if ! command -v "$PYTHON" >/dev/null 2>&1; then
        echo "  !! $PYTHON not found -- the fixture gate CANNOT RUN."
        echo "  !! That is not a pass.  Set PYTHON, or run the jobs on a host that has it."
        return 1
    fi
    rc=0
    for f in \
        "../proof/nonrigid_short_far_witness.py" \
        "../proof/nonrigid_ranking_counterexample.py" \
        "../proof/nonrigid_rank_differential.py" \
        "../proof/hull_invariant_check.py"
    do
        if [ ! -f "$f" ]; then
            echo "  !! missing: $f -- SKIPPED, which is a FAILURE of this gate"
            rc=1
            continue
        fi
        printf '  %-48s ' "$(basename "$f")"
        if "$PYTHON" "$f" > "$OUT-fixture.log" 2>&1; then
            echo "ok"
        else
            echo "FAILED  (see $OUT-fixture.log)"
            rc=1
        fi
    done
    # the one with an argument, and the one whose numbers matter most
    f=../proof/nonrigid_rank_check.py
    if [ -f "$f" ]; then
        printf '  %-48s ' "nonrigid_rank_check.py seven"
        if "$PYTHON" "$f" seven > "$OUT-fixture-seven.log" 2>&1; then
            echo "ok  (expect rigid 7/7, non-rigid 0/7, ranking 0/7)"
            tail -1 "$OUT-fixture-seven.log" | sed 's/^/      /'
        else
            echo "FAILED  (see $OUT-fixture-seven.log)"
            rc=1
        fi
    else
        echo "  !! missing: $f -- SKIPPED, which is a FAILURE of this gate"
        rc=1
    fi
    echo
    return $rc
}

# The self-test is not advisory.  It carries the controls that separate a build
# whose transcription of `fast_check` no longer reproduces the defect (and whose
# re-derived published numbers would therefore mean nothing), a build whose
# corrected relation drops an exact transition, a build whose non-rigid column
# has started certifying things, and a build whose differential is not looking
# at all, from a build that can be trusted.  Any FAILED line means do not
# launch.  The ABSENCE of one only says this suite could not tell.
gate() {
    echo "== self-test ($SELFTEST) =="
    if [ "$SELFTEST" = full ]; then
        "$BIN" selftest --full || { echo; echo "SELF-TEST FAILED -- refusing to launch." >&2; exit 1; }
    else
        "$BIN" selftest || { echo; echo "SELF-TEST FAILED -- refusing to launch." >&2; exit 1; }
    fi
    echo
    fixtures || { echo "FIXTURE GATE FAILED -- refusing to launch." >&2; exit 1; }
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

fixtures)
    fixtures
    ;;

jobs)
    exec "$BIN" jobs
    ;;

probe)
    # Cheap, and the only honest basis for deciding whether a job is worth
    # launching: it measures THIS machine rather than quoting someone else's.
    # Every cost figure in README.md is either measured on a laptop or copied
    # from campaign-recheck's own strided probe, and both are labelled as such.
    # Re-price here before committing to anything longer than minutes.
    JOB=${1:-}
    SAMPLES=${2:-10000}
    if [ -n "$JOB" ]; then
        # shellcheck disable=SC2086
        exec "$BIN" probe "$JOB" --samples "$SAMPLES" $EXTRA
    else
        # shellcheck disable=SC2086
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
    # The audit output is CAPTURED, not just printed.  D2: a sharded run never
    # writes PROVENANCE FAILURE into a shard log -- no shard holds the whole
    # space, so no shard can compare against the published figure.  Only `audit`
    # can, and only on the merged checkpoints.  Grepping the shard logs alone
    # therefore let a voided sharded run fall through to the INCOMPLETE banner,
    # which tells the operator to resume -- and resuming cannot fix a provenance
    # mismatch.  No pipe into tee: its exit status is tee's, not the audit's.
    # shellcheck disable=SC2086
    "$BIN" audit --out "$OUT" --shards "$NSHARDS" --job "$JOB" --chunk "$CHUNK" \
        > "$OUT/audit-$JOB.txt" 2>&1 && AUDIT=0 || AUDIT=$?
    cat "$OUT/audit-$JOB.txt"
    echo "=========================================================================="

    # A budget that ran out and a space that was exhausted must not look alike.
    if grep -l "max-record" "$OUT"/log-"$JOB"-*.txt >/dev/null 2>&1; then
        echo
        echo "*** At least one shard hit --max-record: its COUNTS are exact and its"
        echo "*** YES file is SHORT.  See:"
        grep -l "max-record" "$OUT"/log-"$JOB"-*.txt 2>/dev/null | sed 's/^/      /'
        AUDIT=1
    fi
    # The shard logs AND the audit.  NOT REPRODUCED is included because it is
    # the line `audit` has always printed; the marker lines are new beside it,
    # and a build that has only one of the two is still caught.
    if grep -lE 'PROVENANCE FAILURE|CONTAINMENT VIOLATION|NOT REPRODUCED' \
            "$OUT"/log-"$JOB"-*.txt "$OUT/audit-$JOB.txt" >/dev/null 2>&1; then
        echo
        echo "##########################################################################"
        echo "##  VOID -- a published figure was not reproduced, or a containment     ##"
        echo "##  that holds by construction was violated.  Every column of this run  ##"
        echo "##  was computed by the same pass, so none of it means anything.        ##"
        echo "##                                                                      ##"
        echo "##  DO NOT RESUME.  Resuming re-scans a space; it cannot change what a  ##"
        echo "##  relation computes.  Settle the provenance, or the transcription,    ##"
        echo "##  before this job is run again.  See README.md, \"A provenance      ##"
        echo "##  defect to settle before the five-colour job is specified\".          ##"
        echo "##########################################################################"
        exit 1
    fi

    if [ -n "$failed" ] || [ "$AUDIT" != 0 ]; then
        echo
        echo "##########################################################################"
        echo "##  INCOMPLETE -- the numbers above are not a result.                    ##"
        echo "##  Re-run this script in the same directory to resume, then audit again.##"
        echo "##  Resuming is the right move ONLY for an INCOMPLETE space.  It is the  ##"
        echo "##  wrong move for a VOID, which the banner above would have fired on.   ##"
        echo "##########################################################################"
        echo "The audit that produced this verdict: $OUT/audit-$JOB.txt"
        exit 1
    fi

    echo
    echo "VERDICT TAGS, deduplicated:"
    for tag in RIGID 'RIGID+SUBDELTA' NONRIGID LOST GAINED; do
        printf '  %-16s %s\n' "$tag" "$(grep -c "$tag" "$OUT/YES-$JOB.txt" || true)"
    done
    echo "  -> $OUT/YES-$JOB.txt"
    echo
    echo "A RIGID tag is a theorem about RIGID motion.  It is NOT a non-rigid"
    echo "certificate and must not be published as one."
    echo
    echo "LOST means the shipped checker certified it and the corrected one does not."
    echo "That is NOT a refutation -- for one, ask the checker that exhibits an"
    echo "execution:"
    echo "    grep LOST $OUT/YES-$JOB.txt | cut -d' ' -f2 |"
    echo "        ../target/release/lasso_check -L full <n> --light <light> list"
    echo
    echo "GAINED means the corrected checker certifies it and the shipped one did not."
    echo "Each one is a NEW THEOREM about the RIGID model of Option R -- which is not"
    echo "the model paper/two-colour-impossibility.tex S2 currently describes.  Do not"
    echo "publish a GAINED set before S2 is restated."
    ;;

audit)
    JOB=${1:?usage: run.sh audit <job> [NSHARDS] [outdir]}
    NSHARDS=${2:-$JOBS}
    OUT=${3:-$OUT}
    exec "$BIN" audit --out "$OUT" --shards "$NSHARDS" --job "$JOB" --chunk "$CHUNK"
    ;;

resafe)
    # The two one-liners of README.md ("The two one-liners, which are not
    # jobs"), which are NOT jobs.  By the
    # containment Certified(safe) subseteq Certified(regular) -- the light is
    # read at exactly one site, Checker::readable -- re-verifying a job's
    # regular winners with --light safe re-derives the three- and four-colour
    # safe zeros without sweeping anything.  A PASS here would mean one of the
    # two checkers is unsound.
    JOB=${1:?usage: run.sh resafe <job> [outdir]}
    OUT=${2:-$OUT}
    F="$OUT/YES-$JOB.txt"
    [ -f "$F" ] || { echo "no $F -- run the job first" >&2; exit 2; }
    case "$JOB" in
        n3-*) N=3; L=-L ;;
        n4-*) N=4; L=-L ;;
        n5-*) N=5; L=-L ;;
        n2-classl) N=2; L=-L ;;
        *)    N=2; L= ;;
    esac
    echo "re-verifying the regular winners of $JOB with --light safe, corrected relation"
    # shellcheck disable=SC2086
    grep -E 'RIGID' "$F" | awk '{print $NF}' | sort -u |
        "$BIN" list -n "$N" $L --light safe --relation corrected |
        awk '{c[$1]++} END{printf "  PASS %d   UNCERTIFIED %d\n", c["PASS"], c["UNCERTIFIED"]}'
    echo "Expected: PASS 0.  A PASS would contradict an exhibited execution and means"
    echo "one of the two checkers is unsound."
    echo "UNCERTIFIED is NOT a refutation: it is this over-approximating checker"
    echo "declining to certify.  The safe zeros are theorems because campaign_dual"
    echo "and the two-colour certificate EXHIBIT executions, not because of this line."
    ;;

cover)
    # (C), open question 4.  Everything after `cover` is campaign_cover's own
    # command line; the module IS that program with its YES side re-pointed at
    # this binary's four columns.  Its selftest is its own, and is run here
    # beside this binary's whenever a sweep is launched.
    # Older examples use dashed mode names; the embedded parser takes bare
    # subcommands. Keep those examples working without rebuilding the checker.
    case "${1:-}" in
      --sweep|--phase0|--probe)
        COVER_MODE=${1#--}
        shift
        set -- "$COVER_MODE" "$@"
        ;;
    esac
    # This driver runs from campaign-settle/, while these data files live in
    # its sibling campaign-cover/. Explicit paths also reach the nested gate.
    COVER_RESIDUE=../campaign-cover/residue-3col-regular.txt
    COVER_CERTIFIED=../campaign-cover/certified-3col-regular.txt
    case "${1:-}" in
      sweep|phase0)
        gate
        echo "== cover: campaign_cover's own gate =="
        "$BIN" cover --selftest --threads "$JOBS" \
            --residue "$COVER_RESIDUE" --certified "$COVER_CERTIFIED" || {
            echo "COVER SELF-TEST FAILED -- refusing to launch." >&2; exit 1;
        }
        echo
        ;;
    esac
    # shellcheck disable=SC2086
    exec "$BIN" cover --residue "$COVER_RESIDUE" --certified "$COVER_CERTIFIED" "$@" $EXTRA
    ;;

disjoint)
    # The central test of the repair, and the ONLY thing here that needs
    # anything outside this directory: `lasso_check`, the under-approximating
    # refuter, which is a cargo build in the parent repository.  It is kept
    # external on purpose -- re-implementing a refuter here would mean a second,
    # unvalidated artefact, and a disagreement between the two would then be
    # uninformative.
    #
    # YES and NO must be disjoint.  A PASS from campaign_settle's corrected
    # column and a LIVELOCK from lasso_check on the same algorithm is a
    # contradiction in the same (rigid) model, and that pair is exactly what the
    # defect produced.
    K=${1:-100000}
    SEED=${2:-1}
    LASSO=${LASSO:-../target/release/lasso_check}
    gate
    mkdir -p "$OUT"
    if [ ! -x "$LASSO" ]; then
        echo "lasso_check not found at $LASSO." >&2
        echo "Build it in the parent repository:  cargo build --release --bin lasso_check" >&2
        exit 2
    fi
    "$BIN" draw -n 3 --algorithms "$K" --seed "$SEED" > "$OUT/pop.txt"
    "$BIN" list -n 3 --light regular --relation corrected < "$OUT/pop.txt" > "$OUT/yes.txt"
    # draw/list above use distance-aware algorithms (18 guards). Passing -L
    # here asks the independent checker for 9 guards and rejects the population.
    "$LASSO" full 3 --light regular list < "$OUT/pop.txt" > "$OUT/no.txt"
    # No process substitution: /bin/sh on the server may well be dash, and a
    # `<(...)` here is a syntax error that kills the script before it runs.
    grep '^PASS' "$OUT/yes.txt" | awk '{print $2}' | sort -u > "$OUT/yes-codes.txt"
    grep -i 'livelock' "$OUT/no.txt" | awk '{print $2}' | sort -u > "$OUT/no-codes.txt"
    comm -12 "$OUT/yes-codes.txt" "$OUT/no-codes.txt" > "$OUT/both.txt" || true
    n=$(wc -l < "$OUT/both.txt" | tr -d ' ')
    echo "algorithms certified RIGID and refuted by lasso_check: $n"
    if [ "$n" != 0 ]; then
        echo "CONTRADICTION in the same model.  See $OUT/both.txt." >&2
        exit 1
    fi
    echo "(An empty intersection is a silence, not a proof: it says this population"
    echo " did not separate them.)"
    ;;

*)
    sed -n '2,25p' "$0"
    exit 2
    ;;
esac
