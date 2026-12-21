#!/usr/bin/env bash
# Run in adapter/. Materialize only the pinned SpectralBooks sources.
set -euo pipefail
rev=25d68c071b4859f800ddbe07a3d51f37830104d2
up=../.local/openai
if [ ! -d "$up/.git" ]; then
  mkdir -p "$up"
  git -C "$up" init -q
  git -C "$up" remote add origin https://github.com/openai/math.git
  git -C "$up" sparse-checkout init --cone
  git -C "$up" sparse-checkout set lean/OAI/LinearAlgebra/SpectralBooks
  git -C "$up" fetch --filter=blob:none --depth=1 origin "$rev"
  git -C "$up" checkout --detach FETCH_HEAD
fi
test "$(git -C "$up" rev-parse HEAD)" = "$rev"
test -z "$(git -C "$up" status --porcelain -- lean)"
cmp "$up/lean/lean-toolchain" lean-toolchain
python3 - "$up" <<'PY'
import json, sys, tomllib
from pathlib import Path
pin = tomllib.loads(Path("lakefile.toml").read_text())["require"][0]["rev"]
deps = json.loads((Path(sys.argv[1])/"lean/lake-manifest.json").read_text())["packages"]
assert pin == next(p["rev"] for p in deps if p["name"] == "mathlib")
PY
link_source() {
  if [ ! -L "$2" ]; then ln -s "$1" "$2"; fi
  test "$(readlink "$2")" = "$1"
}
link_source "$up/lean/OAI" OAI
link_source ../BryantTupper.lean BryantTupper.lean
link_source ../BryantTupper BryantTupper
echo "openai/math $rev"
