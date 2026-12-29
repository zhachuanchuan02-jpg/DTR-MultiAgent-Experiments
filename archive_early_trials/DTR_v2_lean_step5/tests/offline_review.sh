#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
if [[ ! -f GATE1_CLOSED ]]; then
  printf '%s\n' 'Only available after the Gate 1 ledger is closed.'
  exit 2
fi
if [[ "${1:-}" != counts && "${1:-}" != lean ]]; then
  printf '%s\n' 'Select counts or lean.'
  exit 2
fi
unset STEP_THESIS_API_KEY STEP_THESIS_BASE_URL
export PYTHONDONTWRITEBYTECODE=1
PY=.venv/bin/python
if [[ "$1" == lean ]]; then
  "$PY" -B src/rejudge.py prefix >logs/rejudge_prefix.log 2>&1
  "$PY" -B src/rejudge.py suffix >logs/rejudge_suffix.log 2>&1
  "$PY" -B src/cap_probe.py recheck >logs/cap_review.log 2>&1
  "$PY" -B src/clean_audit.py >logs/clean_status.log 2>&1
  "$PY" -B src/edge_cli.py >logs/edge_status.log 2>&1
fi
"$PY" -B src/boundary_audit.py >logs/rebuild.log 2>&1
"$PY" -B tests/sources.py
"$PY" -B tests/ledger.py
"$PY" -B src/settle.py
"$PY" -B tests/amounts.py
"$PY" -B src/metrics.py >logs/check_metrics.log
"$PY" -B src/evidence.py >logs/check_evidence.log
"$PY" -B src/group_facts.py
"$PY" -B src/calibration_profile.py
"$PY" -B src/message_audit.py
"$PY" -B src/controls.py
"$PY" -B tests/paired_algebra.py
"$PY" -B src/tip_case.py
"$PY" -B src/probe_stats.py
"$PY" -B src/design_math.py
"$PY" -B src/yield_math.py
"$PY" -B src/digest.py
"$PY" -B src/cost_plan.py
"$PY" -B tests/independent.py
"$PY" -B src/brief_tables.py
"$PY" -B src/plot_gate1.py
"$PY" -B tests/final_gate.py
