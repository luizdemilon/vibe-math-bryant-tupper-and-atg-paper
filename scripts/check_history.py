"""Check the Git history of the reading edition, optionally against the original checkout."""
import argparse
import csv
import datetime
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
EDITION = "ddbcb5343775e60fc0beb56bd8254b824cde816d"
RELEASE = "efbbdd269f096caf1be2f21a5f4ba3f3c1332ed0"
PATHS = """Audit.lean
BryantTupper.lean
BryantTupper/All.lean
BryantTupper/Diameter.lean
BryantTupper/FourSites.lean
BryantTupper/Overlap.lean
BryantTupper/Pullback.lean
BryantTupper/Steiner.lean
BryantTupper/Tree.lean
adapter/Adapter.lean
adapter/AuditAdapter.lean
adapter/cache_roots.py
adapter/lake-manifest.json
adapter/lakefile.toml
adapter/lean-toolchain
adapter/prepare.sh
adapter/verify.sh
checks.py
evidence/rebase/interfaces-636a5081.tsv.gz
evidence/rebase/interfaces-d3032666.tsv.gz
flake.lock
flake.nix
lake-manifest.json
lakefile.toml
lean-toolchain
scripts/StandaloneAPI.lean
scripts/compatibility.py
verify.sh""".splitlines()


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), *args], text=True
    ).strip()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check(source):
    with (ROOT / "evidence/history.tsv").open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    public = [r["public_commit"] for r in rows]
    original = [r["original_commit"] for r in rows]
    require(len(rows) == 43 and original[-1] == RELEASE, "Unexpected source range")
    chain = git(ROOT, "rev-list", "--reverse", "--first-parent", "HEAD").splitlines()
    require(chain[:len(rows)] == public, "Check out main with its complete history")
    replay = chain[len(rows)]
    require(git(ROOT, "rev-parse", replay + "^{tree}") ==
            git(ROOT, "rev-parse", EDITION + "^{tree}"), "Reading edition differs")
    require(git(ROOT, "rev-parse", chain[len(rows)+1] + "^2") == EDITION,
            "Missing original reading edition parent")
    if source:
        require(git(source, "rev-list", "--reverse", RELEASE).splitlines() == original,
                "Source history differs")
    previous = ""
    for row in rows:
        c, old = row["public_commit"], row["original_commit"]
        info = git(ROOT, "show", "-s", "--format=%T%n%aI%n%cI%n%B", c)
        tree, authored, committed, message = info.split("\n", 3)
        utc = datetime.datetime.fromisoformat(authored).astimezone(datetime.timezone.utc)
        require(utc.strftime("%Y-%m-%dT%H:%M:%SZ") == row["author_utc"], c)
        kind = "files" if tree != previous else "record-only"
        previous = tree
        require(row["change"] == kind, c)
        require("Original-Commit: " + old in message.splitlines(), c)
        require(message.endswith("Projection: " + kind), c)
        visible = git(ROOT, "ls-tree", "-r", c)
        require(visible == git(ROOT, "ls-tree", "-r", c, "--", *PATHS), c)
        if source:
            require(visible == git(source, "ls-tree", "-r", old, "--", *PATHS),
                    f"Selected files differ at {old}")
            data = git(source, "show", "-s", "--format=%T%n%aI%n%cI%n%B", old)
            src_tree, a, b, text = data.split("\n", 3)
            require((authored, committed) == (a, b), c)
            prefix = "[record only] " if kind == "record-only" else ""
            expected = (prefix + text + "\n\nOriginal-Commit: " + old +
                        "\nOriginal-Tree: " + src_tree + "\nProjection: " + kind)
            require(message == expected, c)
    print(f"Checked {len(rows)} imported commits and the original reading edition.")
    if source:
        print("Matched source order, dates, messages, tree IDs and every selected file.")
    else:
        print("Public history only. The original checkout was not compared.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Optional original repository path")
    check(parser.parse_args().source)
