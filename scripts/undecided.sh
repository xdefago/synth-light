#!/bin/sh
# Sort every algorithm of a model into YES / NO / UNDECIDED.
#
#     fast_check  says PASS      => the algorithm provably solves rendezvous  (sound YES)
#     lasso_check says LIVELOCK  => it provably does NOT solve rendezvous     (sound NO)
#     lasso_check says UNKNOWN   => NOTHING follows.  Not "it works".
#
#     UNDECIDED = neither certified by fast_check nor refuted by lasso_check.
#
# UNDECIDED is NOT a fixed mathematical object the way YES and NO are: it is
# whatever is left over at the budgets used below, and it shrinks as they grow.
# Quote it together with the budgets that produced it.
#
# Two passes, because the work is wildly skewed: the exact FSYNC and SSYNC
# filters settle ~99.97% of the space at ~0.1 us each, so the expensive ASYNC
# lasso search should only ever meet the survivors.
#
#   pass 1   default budgets (1500, 20000) over the whole space, 8 threads
#   pass 2   budgets 20000,400000 over pass 1's survivors, split across $JOBS
#            processes because `list` is single threaded
#
# Measured on an unbiased 800-algorithm sample of pass 1's three-colour
# survivors: pass 2 refuted 785 of 800, leaving 15.  `dual_check` on the same
# 800 left 314, and refuted none of those 15 -- so it is subsumed and is not
# run here.  See also `src/bin/dual_check.rs`, kept as an independent second
# opinion.
#
# Usage:
#     scripts/undecided.sh 2 full   regular  /tmp/out
#     scripts/undecided.sh 3 lfull  regular  /tmp/out
#     JOBS=16 scripts/undecided.sh 3 lfull safe /tmp/out
#     ALL=1 scripts/undecided.sh 2 full regular /tmp/out   # no symmetry quotient
#
# Both checkers enumerate one representative per colour-permutation class by
# default, and both a YES and a NO carry across a class, so the quotient loses
# nothing; ALL=1 spends the extra factor of n! to say so in full.  At three
# colours that is 387 420 489 instead of 64 580 166.
set -eu

N=${1:?usage: undecided.sh <n_colours> <full|lfull> <atomic|regular|safe> <outdir>}
CLASS=${2:?}
LIGHT=${3:?}
OUT=${4:?}
JOBS=${JOBS:-8}
BUDGETS=${BUDGETS:-20000,400000}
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

echo "== pass 0: fast_check -- the sound YES side =="
# shellcheck disable=SC2086
"$FC" $LFLAG full "$N" --light "$LIGHT" search $ALLFLAG > "$OUT/fast_check.log" 2>&1 || true
grep '^SOLUTION' "$OUT/fast_check.log" | awk '{print $2}' | sort > "$OUT/YES.txt" || true
echo "   certified YES (canonical): $(wc -l < "$OUT/YES.txt")"

echo "== pass 1: lasso_check, default budgets, whole space =="
# shellcheck disable=SC2086
"$LC" $LFLAG full "$N" --light "$LIGHT" search $ALLFLAG --show 0 --out "$OUT/survivors1.txt" 2>&1 \
    | grep -vE '^\s+[0-9.]+%' | tee "$OUT/pass1.log"
sed -i.bak '/^$/d' "$OUT/survivors1.txt" 2>/dev/null || true; rm -f "$OUT/survivors1.txt.bak"
echo "   survivors: $(wc -l < "$OUT/survivors1.txt")"

echo "== pass 2: lasso_check, budgets $BUDGETS, on the survivors, $JOBS ways =="
rm -rf "$OUT/chunks"; mkdir -p "$OUT/chunks"
if [ -s "$OUT/survivors1.txt" ]; then
  NL=$(wc -l < "$OUT/survivors1.txt")
  PER=$(( (NL + JOBS - 1) / JOBS )); [ "$PER" -lt 1 ] && PER=1
  split -l "$PER" "$OUT/survivors1.txt" "$OUT/chunks/c"
  for f in "$OUT/chunks"/c*; do
    # shellcheck disable=SC2086
    "$LC" $LFLAG full "$N" --light "$LIGHT" --budgets "$BUDGETS" list < "$f" > "$f.out" 2>&1 &
  done
  wait
  cat "$OUT/chunks"/*.out > "$OUT/pass2.log"
  grep -i '^UNKNOWN' "$OUT/pass2.log" | awk '{print $NF}' | sort > "$OUT/UNKNOWN.txt"
else
  : > "$OUT/UNKNOWN.txt"
fi
echo "   survivors: $(wc -l < "$OUT/UNKNOWN.txt")"

echo "== result =="
# An algorithm both certified and refuted would mean one of the two checkers is
# unsound.  That is a finding to report, never something to tune away.
comm -23 "$OUT/YES.txt" "$OUT/UNKNOWN.txt" > "$OUT/SOUNDNESS_VIOLATION.txt"
comm -13 "$OUT/YES.txt" "$OUT/UNKNOWN.txt" > "$OUT/UNDECIDED.txt"

V=$(wc -l < "$OUT/SOUNDNESS_VIOLATION.txt")
if [ "$V" -ne 0 ]; then
  echo "*** SOUNDNESS VIOLATION: $V algorithms are BOTH certified by fast_check"
  echo "*** and refuted by lasso_check.  One of the two is unsound."
  echo "*** See $OUT/SOUNDNESS_VIOLATION.txt -- do not tune around this."
  exit 1
fi

echo "  YES       (canonical): $(wc -l < "$OUT/YES.txt")"
echo "  UNDECIDED (canonical): $(wc -l < "$OUT/UNDECIDED.txt")   -> $OUT/UNDECIDED.txt"
echo "  YES and NO are disjoint."
echo
echo "  Reminder: UNDECIDED means only that neither checker spoke.  It is not"
echo "  evidence that these algorithms work, and not evidence that they fail."
