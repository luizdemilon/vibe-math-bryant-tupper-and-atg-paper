#!/usr/bin/env bash
# Run from the repository root with nix develop -c bash verify.sh
set -euo pipefail
set -x
python3 --version
lean --version
lake --version
python3 checks.py
lake update
git -C .lake/packages/mathlib rev-parse HEAD
lake exe cache get
lake build
lake env lean Audit.lean
