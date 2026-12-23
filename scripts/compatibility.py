"""Compare the frozen Lean targets with local revision d3032666.

A fingerprint covers the declaration kind, kernel type, universe parameters,
definition value when visible, and exact axiom list. Theorem proof terms
and the source module may change. Fingerprints detect regressions, while
Lean itself checks the proofs. Both sides must use the same Lean revision.
"""
from pathlib import Path
import gzip
import hashlib

root = Path(__file__).resolve().parents[1]
baseline = root / "evidence/rebase/interfaces-d3032666.tsv.gz"


# The digest is on the uncompressed, pre-edit rows. Rebuilding the current
# library never regenerates its own specification.
digest = "c9031a1d4c2f3c5a184c89387d0a3e2b7ef1481fcc96c8ae783d2dee4b58b3d9"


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


def compare(track, lines, *, run_kernel=False):
    data = gzip.decompress(baseline.read_bytes())
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("Frozen reference has changed")
    prefix = track + "\t"
    before = signatures(line[len(prefix):] for line in data.decode().splitlines()
                        if line.startswith(prefix))
    after = signatures(lines)
    if not before or not after:
        raise ValueError(f"Missing {track} signatures")
    missing = sorted(before.keys() - after.keys())
    changed = sorted(n for n in before.keys() & after.keys() if before[n] != after[n])
    # Never allow the conversion fallback for different kinds, parameters or axioms.
    invalid = [n for n in changed if track != "integrated" or
               any(before[n][k] != after[n][k] for k in (0, 2, 4))]
    if missing or invalid:
        for n in invalid[:20]:
            print("Changed", n, before[n], after[n])
        raise ValueError(f"{track}: {len(missing)} missing, {len(invalid)} incompatible. Missing {missing[:20]}")
    if track == "integrated":
        evidence = baseline.with_name("conversions.tsv")
        if run_kernel:
            from conversion import verify
            actual = verify(set(changed)) if changed else ""
        else:
            actual = evidence.read_text()
        # Require an exact one-for-one relation to the current hashes and
        # the result tags emitted only after both kernel checks succeeded.
        expected = [f"CONVERTED\t{n}\t{after[n][1]}\t{after[n][3]}" for n in changed]
        if sorted(actual.splitlines()) != expected:
            raise ValueError("Lean conversion report does not match the changed expressions")
        if run_kernel:
            evidence.write_text(actual)
        count = sum(before[n][1] != after[n][1] for n in changed)
        print(f"{len(changed)} conversion checks, including {count} type comparisons")
    print(f"{track}: {len(before)} frozen signatures and axiom lists preserved"
          f" ({len(after.keys()-before.keys())} other exported names)")


if __name__ == "__main__":
    import sys
    compare(sys.argv[1], Path(sys.argv[2]).read_text().splitlines())
