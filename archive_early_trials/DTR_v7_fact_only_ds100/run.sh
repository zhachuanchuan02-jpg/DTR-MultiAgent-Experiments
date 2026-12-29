#!/bin/bash
set -e
set +x
cd "$(dirname "$0")"
N=${1:-100}
THINKING=${2:-disabled}
set -a
source "$HOME/.config/dtr_v5_ds/api.env"
set +a
exec python3 -u pilot.py --live --n "$N" --thinking "$THINKING"
