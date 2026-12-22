#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
n=${1:-20}
case "$n" in
20) log=pilot.log ;;
150) log=formal.log ;;
*) exit 2 ;;
esac
{ lean_env/runlean --version && lean_env/runlean Smoke.lean; } | tee lean_env/smoke.log
grep -q 'pilotSmoke' lean_env/smoke.log
python3 -u pilot.py --n "$n" 2>&1 | tee -a "$log"
python3 report.py "$n"
