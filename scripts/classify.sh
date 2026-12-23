#!/bin/sh
# Sort every algorithm of a model into YES / NO / UNDECIDED.
#
#     fast_check  says PASS      => the algorithm provably solves rendezvous  (sound YES)
#     lasso_check says LIVELOCK  => it provably does NOT solve rendezvous     (sound NO)
#     lasso_check says UNKNOWN   => NOTHING follows.  Not "it works".
#
#     UNDECIDED = neither certified by fast_check nor refuted by lasso_check.
#
# This supersedes scripts/undecided.sh, which stopped after the ASYNC budget
# pass.  The difference is the third pass below.
#
# THE THREE PASSES, cheapest first.
#
#   1  lasso_check over the whole space at ASYNC budgets 20000,400000.  The
#      exact FSYNC and SSYNC filters settle ~99.99% of it at ~0.1 us each.
#
#   2  the survivors again at a much larger budget, with --skip-dfs --lean-bfs.
#      The breadth-first pass finds essentially all the deep lassos and, storing
#      two bits instead of a 64-byte Edge, fits ~4x the states in the same RAM.
#
#   3  the survivors again under --flight-keep 0.  A Look may then only catch
#      the other robot at the position it is leaving from, never strictly
#      inside a flight.  That is a SUBSET of the seven sampled fractions, so it
#      only removes adversary moves and a NO stays sound; the quotient graph
#      collapses, so the same budget reaches enormously deeper into it.  This
#      pass is what empties the three-colour residue: at three colours,
#      regular lights, class L, passes 1 and 2 leave 400 canonical algorithms
#      open and pass 3 refutes all 400, most of them in under a second.
#
# Usage:
#     scripts/classify.sh 2 full   regular  /tmp/out
#     scripts/classify.sh 3 lfull  regular  /tmp/out
#     JOBS=4 BIG=25600000 scripts/classify.sh 3 lfull safe /tmp/out
#
# Memory, not time, is the limit on BIG: the lean breadth-first pass costs
# about 270 bytes per state, so 12.8M states is ~3.5 GB per process and JOBS
# must be chosen against the RAM actually available.
set -eu

N=${1:?usage: classify.sh <n_colours> <full|lfull> <atomic|regular|safe> <outdir>}
CLASS=${2:?}
LIGHT=${3:?}
OUT=${4:?}
JOBS=${JOBS:-4}
SMALL=${SMALL:-20000,400000}
BIG=${BIG:-12800000}
ALLFLAG=""
if [ "${ALL:-0}" = "1" ]; then ALLFLAG="--all"; fi

ROOT=$(cd "$(dirname "$0")/.." && pwd)
LC=$ROOT/target/release/lasso_check
FC=$ROOT/target/release/fast_check
mkdir -p "$OUT"

case "$CLASS" in
  lfull) LFLAG=-L ;;
  full)  LFLAG= ;;
  *) echo "class must be 'full' or 'lfull'" >&2; exit 2 ;;
esac

# split a file $1 across $JOBS copies of lasso_check with extra flags $3.., into $2.log
run_split() {
  _in=$1; _tag=$2; shift 2
  _n=$(grep -c . "$_in" || true)
  if [ "$_n" -eq 0 ]; then : > "$OUT/$_tag.log"; : > "$OUT/$_tag.unk"; return; fi
  rm -rf "$OUT/$_tag.d"; mkdir -p "$OUT/$_tag.d"
  _per=$(( (_n + JOBS - 1) / JOBS )); [ "$_per" -lt 1 ] && _per=1
  split -l "$_per" "$_in" "$OUT/$_tag.d/c"
  for f in "$OUT/$_tag.d"/c??; do
    # shellcheck disable=SC2086
    "$LC" $LFLAG full "$N" --light "$LIGHT" "$@" list < "$f" > "$f.out" 2>&1 &
  done
  wait
  cat "$OUT/$_tag.d"/c*.out > "$OUT/$_tag.log"
  grep '^UNKNOWN' "$OUT/$_tag.log" | awk '{print $NF}' | sort > "$OUT/$_tag.unk"
}

echo "== pass 0: fast_check -- the sound YES side =="
# shellcheck disable=SC2086
"$FC" $LFLAG full "$N" --light "$LIGHT" search $ALLFLAG > "$OUT/fast_check.log" 2>&1 || true
grep '^SOLUTION' "$OUT/fast_check.log" | awk '{print $2}' | sort > "$OUT/YES.txt" || true
echo "   certified YES: $(grep -c . "$OUT/YES.txt" || true)"

echo "== pass 1: lasso_check, budgets $SMALL, whole space =="
# shellcheck disable=SC2086
"$LC" $LFLAG full "$N" --light "$LIGHT" --budgets "$SMALL" search $ALLFLAG --show 0 \
    --out "$OUT/surv1.txt" 2>&1 | grep -vE '^\s+[0-9.]+%' | tee "$OUT/pass1.log"
sort -o "$OUT/surv1.txt" "$OUT/surv1.txt"
echo "   survivors: $(grep -c . "$OUT/surv1.txt" || true)"

echo "== pass 2: budget $BIG, lean breadth-first, $JOBS ways =="
run_split "$OUT/surv1.txt" pass2 --budgets "$BIG" --skip-dfs --lean-bfs
echo "   survivors: $(grep -c . "$OUT/pass2.unk" || true)"

echo "== pass 3: same budget, flight sampling restricted to the fraction 0 =="
run_split "$OUT/pass2.unk" pass3 --budgets "$BIG" --skip-dfs --lean-bfs --flight-keep 0
cp "$OUT/pass3.unk" "$OUT/UNKNOWN.txt"
echo "   survivors: $(grep -c . "$OUT/UNKNOWN.txt" || true)"

echo "== result =="
# An algorithm both certified and refuted would mean one of the two checkers is
# unsound.  That is a finding to report, never something to tune away.
comm -23 "$OUT/YES.txt" "$OUT/UNKNOWN.txt" > "$OUT/SOUNDNESS_VIOLATION.txt"
comm -13 "$OUT/YES.txt" "$OUT/UNKNOWN.txt" > "$OUT/UNDECIDED.txt"

V=$(grep -c . "$OUT/SOUNDNESS_VIOLATION.txt" || true)
if [ "$V" -ne 0 ]; then
  echo "*** SOUNDNESS VIOLATION: $V algorithms are BOTH certified by fast_check"
  echo "*** and refuted by lasso_check.  One of the two is unsound."
  echo "*** See $OUT/SOUNDNESS_VIOLATION.txt -- do not tune around this."
  exit 1
fi

echo "  YES       : $(grep -c . "$OUT/YES.txt" || true)"
echo "  UNDECIDED : $(grep -c . "$OUT/UNDECIDED.txt" || true)   -> $OUT/UNDECIDED.txt"
echo "  YES and NO are disjoint."
echo
echo "  Reminder: UNDECIDED means only that neither checker spoke.  It is not"
echo "  evidence that these algorithms work, and not evidence that they fail."
echo "  It is also not a fixed object: it is whatever survives the budget and"
echo "  the abstraction knobs above, so quote it together with them."
