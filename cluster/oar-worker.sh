#!/bin/bash
set -eu
export PATH="$HOME/.cargo/bin:$PATH"
if ! command -v python3 >/dev/null 2>&1 && [ -f /etc/profile.d/modules.sh ]; then
    source /etc/profile.d/modules.sh
    module load python/anaconda3
fi
cd "$(dirname "$0")/.."
exec python3 scripts/lip6_campaign.py worker "$@"
