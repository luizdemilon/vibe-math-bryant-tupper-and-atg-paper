#!/usr/bin/env bash
# Run from adapter/ inside the root flake shell.
set -euo pipefail
set -x
bash prepare.sh
lean --version
lake --version
lake update
git -C .lake/packages/mathlib rev-parse HEAD
python3 - <<'PY'
import json
from pathlib import Path

def revisions(root):
    manifest = json.loads(Path(root, "lake-manifest.json").read_text())
    return {p["name"]: p["rev"] for p in manifest["packages"]}

upstream = revisions("../.local/openai/lean")
local = revisions(".")
for name, commit in local.items():
    if upstream.get(name) != commit:
        raise SystemExit(f"Revision mismatch for {name}")
print(f"All {len(local)} adapter dependency revisions match openai/math")
PY
read -r -a roots <<< "$(python3 cache_roots.py)"
test "${#roots[@]}" -gt 0
lake exe cache get "${roots[@]}"
lake build Adapter
lake env lean AuditAdapter.lean
