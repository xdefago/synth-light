#!/bin/sh
set -eu
cd /work
TARGET=x86_64-unknown-linux-musl
export CARGO_BUILD_JOBS=2
export RUSTFLAGS='-C target-cpu=x86-64 -C target-feature=+crt-static'
apk add --no-cache python3 binutils file
mkdir -p offline-bin
rustc -O --target "$TARGET" -C target-cpu=x86-64 -C target-feature=+crt-static \
    -o offline-bin/campaign_settle campaign-settle/campaign_settle.rs
cargo build --locked --release --target "$TARGET" --bin lasso_check
cp "target/$TARGET/release/lasso_check" offline-bin/lasso_check
cargo test --locked --release --target "$TARGET" --bin lasso_check --no-run \
    --message-format=json > offline-bin/test-build.json
python3 - <<'PY'
import json
from pathlib import Path
import shutil
for line in Path('offline-bin/test-build.json').read_text().splitlines():
    rec = json.loads(line)
    if rec.get('executable') and rec.get('profile', {}).get('test'):
        shutil.copy2(rec['executable'], 'offline-bin/lasso_check_tests')
        break
else:
    raise SystemExit('Cargo did not produce the lasso test executable')
PY
for bin in campaign_settle lasso_check lasso_check_tests; do
    file "offline-bin/$bin"
    if readelf -l "offline-bin/$bin" | grep -q INTERP; then
        echo "Unexpected dynamic interpreter: $bin" >&2
        exit 1
    fi
    if readelf -d "offline-bin/$bin" | grep -q NEEDED; then
        echo "Unexpected dynamic library: $bin" >&2
        exit 1
    fi
done
rustc -vV > offline-bin/rustc-version.txt
offline-bin/lasso_check_tests --test-threads 2
