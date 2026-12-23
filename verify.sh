#!/usr/bin/env bash
# Run from the repository root with nix develop -c bash verify.sh
set -euo pipefail
set -x
python3 --version
lean --version
lake --version
python3 checks.py
if [ "${ATG_REUSE_BUILD:-0}" = 0 ] || [ ! -d .lake/packages/mathlib/.git ]; then
  lake update
  lake exe cache get
fi
git -C .lake/packages/mathlib rev-parse HEAD
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
LEAN_NUM_THREADS="${ATG_BUILD_JOBS:-${LEAN_NUM_THREADS:-1}}" lake build
lake env lean -j"${LEAN_NUM_THREADS:-1}" Audit.lean
mkdir -p .local
lake env lean -j"${LEAN_NUM_THREADS:-1}" scripts/StandaloneAPI.lean > .local/standalone-interface.log
python3 scripts/compatibility.py standalone .local/standalone-interface.log
