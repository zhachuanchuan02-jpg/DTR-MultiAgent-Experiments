#!/bin/bash
set -e
cd "$(dirname "$0")"
N=${1:-100}
MAX_USED=${2:-92}
exec python3 -B -u pilot.py --live --n "$N" --max-used-7d "$MAX_USED"
