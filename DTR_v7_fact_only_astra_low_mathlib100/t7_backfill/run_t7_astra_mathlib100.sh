#!/bin/bash
set -eu
cd '/Users/chen/cc随手做/DTR_v7_fact_only_astra_low_mathlib100'
exec python3 -B -u /tmp/run_t7_tip_only_astra.py --resume --max-used-pct 96 "$@"
