#!/bin/sh
# Launch campaign_cover on a server.  No cargo, no crates.io, no network.
#
#   ./run.sh selftest                 the controls; everything below gates on it
#   ./run.sh phase0                   re-derive the 537 residue apart parts
#   ./run.sh census                   how big the job is, measured on the residue
#   ./run.sh probe 0,12               phase 1 on named apart parts, with rates
#   ./run.sh sweep 0 8                phase 1, shard 0 of 8
#   ./run.sh audit 0 8                re-read shard 0's results and re-check them
#   ./run.sh certs 0 8 > certs.json   pull its certificates out for the validator
#
# Everything is resumable: re-running `sweep` with the same arguments picks up
# at the apart part the last run was interrupted in.  Nothing is ever skipped
# silently -- a results file that does not match the configuration is refused.

set -eu
cd "$(dirname "$0")"

BIN=./campaign_cover
SRC=campaign_cover.rs
OUT=${OUT:-out}
THREADS=${THREADS:-}
BUDGETS=${BUDGETS:-20000,400000}
EXTRA=${EXTRA:-}

[ -n "$THREADS" ] && TH="--threads $THREADS" || TH=""

build() {
    if [ ! -x "$BIN" ] || [ "$SRC" -nt "$BIN" ]; then
        echo "building: rustc -O -o $BIN $SRC"
        rustc -O -o "$BIN" "$SRC"
    fi
}

gate() {
    # The self-test is not advisory.  It carries the controls that separate a
    # build that reports NO when the budget runs out, a build whose pattern
    # extraction under-reports a co-located rule, and a build whose
    # over-approximation has the hole described in campaign_cover.rs's header,
    # from a build that is sound.  A campaign measured in core-years must not
    # start on an unsound one.
    echo "== self-test =="
    if ! "$BIN" selftest; then
        echo
        echo "SELF-TEST FAILED -- refusing to launch."
        exit 1
    fi
    echo
}

build
mkdir -p "$OUT"
MODE=${1:-sweep}
shift || true

case "$MODE" in
selftest)
    "$BIN" selftest --full
    ;;
phase0)
    gate
    SHARD=${1:-0}; N=${2:-1}
    exec "$BIN" phase0 $TH --shard "$SHARD/$N" --out "$OUT" $EXTRA
    ;;
census)
    gate
    exec "$BIN" census $TH --nparts "${1:-537}" --bench-n "${2:-200}" $EXTRA
    ;;
bench)
    exec "$BIN" bench $TH --nparts "${1:-3}" --bench-n "${2:-200}" $EXTRA
    ;;
probe)
    gate
    exec "$BIN" probe $TH --parts "${1:-0,268}" --max-leaves "${2:-200000}" $EXTRA
    ;;
sweep)
    gate
    SHARD=${1:-0}; N=${2:-1}
    echo "== shard $SHARD/$N, budgets $BUDGETS, out $OUT =="
    exec "$BIN" sweep $TH --shard "$SHARD/$N" --budgets "$BUDGETS" --out "$OUT" $EXTRA
    ;;
audit)
    SHARD=${1:-0}; N=${2:-1}
    exec "$BIN" audit --shard "$SHARD/$N" --budgets "$BUDGETS" --out "$OUT" $EXTRA
    ;;
certs)
    SHARD=${1:-0}; N=${2:-1}
    exec "$BIN" certs --shard "$SHARD/$N" --budgets "$BUDGETS" --out "$OUT" $EXTRA
    ;;
*)
    "$BIN" --help
    exit 2
    ;;
esac
