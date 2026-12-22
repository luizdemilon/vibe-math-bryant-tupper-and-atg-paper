"""Compare the current exported Lean surface with local revision 636a5081.

A fingerprint covers the declaration kind, kernel type, universe parameters,
definition value when visible, and exact axiom list. Theorem proof terms
and the source module may change. Fingerprints detect regressions, while
Lean itself checks the proofs. Both sides must use the same Lean revision.
"""
from pathlib import Path
import gzip

root = Path(__file__).resolve().parents[1]
baseline = root / "evidence/rebase/interfaces-636a5081.tsv.gz"


def signatures(lines):
    result = {}
    for line in lines:
        if not line.startswith("SIG\t"):
            continue
        _, name, module, kind, typ, levels, body, axioms = line.rstrip().split("\t")
        row = (kind, typ, levels, body, axioms)
        if name in result and row != result[name]:
            raise ValueError(f"Conflicting signatures: {name} in {module}")
        result[name] = row
    return result


def compare(track, lines):
    with gzip.open(baseline, "rt") as stream:
        prefix = track + "\t"
        before = signatures(line[len(prefix):] for line in stream if line.startswith(prefix))
    after = signatures(lines)
    if not before or not after:
        raise ValueError(f"Missing {track} signatures")
    missing = sorted(before.keys() - after.keys())
    changed = sorted(n for n in before.keys() & after.keys() if before[n] != after[n])
    if missing or changed:
        for n in changed[:20]:
            print("Changed", n, before[n], after[n])
        raise ValueError(f"{track}: {len(missing)} missing, {len(changed)} changed. Missing {missing[:20]}")
    print(f"{track}: {len(before)} baseline signatures and axiom lists preserved"
          f" ({len(after.keys()-before.keys())} additional names)")


if __name__ == "__main__":
    import sys
    compare(sys.argv[1], Path(sys.argv[2]).read_text().splitlines())
