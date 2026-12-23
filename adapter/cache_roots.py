"""List the mathlib imports in the pinned adapter's source dependency graph."""
from pathlib import Path
import re

visited = set()
roots = set()


def visit(module):
    if module.startswith("Mathlib"):
        roots.add(module)
        return
    if module in visited:
        return
    visited.add(module)
    src = Path(*module.split(".")).with_suffix(".lean").read_text()
    for dep in re.findall(r"^(?:public )?import ([\w.]+)", src, flags=re.M):
        visit(dep)


visit("Adapter")
print(*sorted(roots))
