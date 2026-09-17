#!/bin/sh
# Launch the five-colour campaign on one multi-core box, one shard per group of
# cores, detached, with logs and checkpoints.  Safe to re-run: each shard picks
# up from its own checkpoint.
#
#   ./run.sh safe            # the open question  (default)
#   ./run.sh regular         # the census, counting only
#   SHARDS=4 ./run.sh safe   # split across 4 processes instead of 1
set -eu

LIGHT="${1:-safe}"
LEVEL="${LEVEL:-free}"
COLORS="${COLORS:-5}"
SHARDS="${SHARDS:-1}"
DIR="${DIR:-results-$COLORS-$LEVEL-$LIGHT}"

[ -x ./campaign ] || { echo "build first: rustc -O -o campaign campaign.rs" >&2; exit 1; }

echo "verifying the binary..."
./campaign --selftest || { echo "SELF-TEST FAILED - do not trust this build" >&2; exit 1; }

mkdir -p "$DIR"

# the regular-light census produces ~10^8 solutions; keep the count, not the list
if [ "$LIGHT" = regular ]; then RECORD="--max-record 0"; else RECORD=""; fi

i=0
while [ "$i" -lt "$SHARDS" ]; do
  nohup ./campaign --colors "$COLORS" --level "$LEVEL" --light "$LIGHT" \
        --shard "$i/$SHARDS" $RECORD \
        --out "$DIR/solutions-$i.txt" --state "$DIR/state-$i.txt" \
        > "$DIR/log-$i.txt" 2>&1 &
  echo "shard $i/$SHARDS -> pid $! (log: $DIR/log-$i.txt)"
  i=$((i + 1))
done

cat <<TXT

started. to follow:
  tail -f $DIR/log-*.txt
to collect when finished:
  sort -u $DIR/solutions-*.txt > $DIR/solutions.txt && wc -l < $DIR/solutions.txt
TXT
