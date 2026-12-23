"""Create a portable pdfLaTeX upload from the manuscript's explicit inputs."""
import argparse
import gzip
import io
from pathlib import Path
import re
import tarfile

PAPER = Path(__file__).resolve().parents[1] / "paper"


def sources():
    files = {}
    queue = ["main.tex"]
    while queue:
        name = queue.pop()
        if name in files:
            continue
        if not re.fullmatch(r"[a-z-]+\.tex", name):
            raise ValueError(f"Unexpected manuscript input {name!r}")
        source = PAPER / name
        if source.is_symlink():
            raise ValueError(f"Expected a regular file for {name}")
        files[name] = source.read_bytes()
        text = files[name].decode("utf-8")
        for item in re.findall(r"\\input\{([^}]+)\}", text):
            queue.append(item if item.endswith(".tex") else item + ".tex")
    return files


def package(output):
    files = sources()
    with output.open("xb") as raw, gzip.GzipFile(
        filename="", fileobj=raw, mode="wb", mtime=0
    ) as compressed, tarfile.open(
        mode="w|", fileobj=compressed, format=tarfile.USTAR_FORMAT
    ) as archive:
        for name, data in sorted(files.items()):
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            archive.addfile(entry, io.BytesIO(data))
    print(f"Packaged {len(files)} files in {output}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New archive path ending in .tar.gz")
    path = parser.parse_args().output
    if not path.name.endswith(".tar.gz"):
        parser.error("Use a new .tar.gz filename")
    package(path)
