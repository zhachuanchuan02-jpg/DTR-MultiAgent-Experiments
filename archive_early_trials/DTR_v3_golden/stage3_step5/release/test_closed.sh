#!/bin/bash -p
set -eu
cd "$(dirname "$0")/.."
run_guarded() {
  /usr/bin/env -i PATH="$PWD/release/guard_bin" HOME="$PWD/release/no-home" TMPDIR="$PWD/tmp" LANG=en_US.UTF-8 "$@"
}
rc=0
run_guarded ./run_stage3.py --live --resume || rc=$?
test "$rc" = 2
echo "CLI exit=$rc"
run_guarded ./release/guard_bin/python3 --constructors
